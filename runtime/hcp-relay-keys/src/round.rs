//! Four-member development signer. Lean checks the roster pin and
//! both candidates at enrollment. This helper owns the persistent round rules.
//! All cooperating processes for one seed must share the same intact node.
use super::{fixed, invalid, staged, VOTE_DOMAIN};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

pub(super) mod series;

pub(super) const DOMAIN: &[u8] = b"VERTRA_ROUND_V1";
const QC_DOMAIN: &[u8] = b"VERTRA_QC_V1";
pub(super) const STATE_DOMAIN: &[u8] = b"VERTRA_ROUND_STATE_V1";
const MAX_TARGET: usize = 4096;
const LOCKED: &str = "locked: intervening prevote QC required";
const PRECOMMIT: &str = "same-round prevote QC required";
type Pin = [u8; 32];
type Roster = [u8; 128];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
enum Phase {
    Prevote = 0,
    Precommit = 1,
}

fn phase(arg: &OsStr) -> io::Result<Phase> {
    match arg.to_str() {
        Some("prevote") => Ok(Phase::Prevote),
        Some("precommit") => Ok(Phase::Precommit),
        _ => Err(invalid("expected prevote or precommit")),
    }
}

fn number(arg: &OsStr) -> io::Result<u64> {
    arg.to_str()
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| invalid("expected unsigned 64-bit number"))
}

fn pin(arg: &OsStr) -> io::Result<Pin> {
    let text = arg.to_str().unwrap_or("");
    if text.len() != 64
        || !text
            .bytes()
            .all(|c| c.is_ascii_digit() || matches!(c, b'a'..=b'f'))
    {
        return Err(invalid("expected lowercase committee pin"));
    }
    let mut bytes = [0; 32];
    for (pair, byte) in text.as_bytes().chunks_exact(2).zip(&mut bytes) {
        *byte = u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap();
    }
    Ok(bytes)
}

fn bounded(path: &Path, max: usize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    File::open(path)?
        .take((max + 1) as u64)
        .read_to_end(&mut bytes)?;
    if bytes.len() > max {
        return Err(invalid("oversized round input"));
    }
    Ok(bytes)
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> io::Result<&'a [u8]> {
    let (field, rest) = input
        .split_at_checked(n)
        .ok_or_else(|| invalid("truncated round data"))?;
    *input = rest;
    Ok(field)
}

fn array<const N: usize>(input: &mut &[u8]) -> io::Result<[u8; N]> {
    Ok(take(input, N)?.try_into().unwrap())
}

fn frame(bytes: &mut &[u8]) -> io::Result<Vec<u8>> {
    let mut digits = Vec::new();
    loop {
        match array(bytes)? {
            [0] => return Ok(digits),
            [1] => digits.push(take(bytes, 1)?[0]),
            _ => return Err(invalid("invalid vote frame")),
        }
    }
}

// Match TransferCodec.encodeVoteTarget. Nat uses minimal little-endian
// base-256 digits; zero is the empty frame. The original round and phase
// belong to the *proposal* and must survive reproposal byte for byte.
struct Proposal {
    height: u64,
    block: [u8; 32],
    parent: [u8; 32],
    before: [u8; 32],
    after: [u8; 32],
}

fn proposal(pin: &Pin, bytes: &[u8]) -> io::Result<Proposal> {
    let mut fields = bytes
        .strip_prefix(VOTE_DOMAIN)
        .ok_or_else(|| invalid("wrong vote domain"))?;
    if frame(&mut fields)? != *pin || frame(&mut fields)? != [1] {
        return Err(invalid("wrong committee or epoch"));
    }
    let digits = frame(&mut fields)?;
    if digits.is_empty() || digits.len() > 8 || digits.last() == Some(&0) {
        return Err(invalid("expected a canonical positive u64 height"));
    }
    let mut height = [0; 8];
    height[..digits.len()].copy_from_slice(&digits);
    for _ in 0..2 {
        if frame(&mut fields)?.last() == Some(&0) {
            return Err(invalid("noncanonical natural number"));
        }
    }
    let mut digest = || -> io::Result<[u8; 32]> {
        frame(&mut fields)?
            .try_into()
            .map_err(|_| invalid("wrong proposal digest width"))
    };
    let result = Proposal {
        height: u64::from_le_bytes(height),
        block: digest()?,
        parent: digest()?,
        before: digest()?,
        after: digest()?,
    };
    // Snapshot, topology, cochain and evidence roots also have fixed width.
    for _ in 0..4 {
        digest()?;
    }
    if frame(&mut fields)? != [2] || !fields.is_empty() {
        return Err(invalid("expected Valid judgment and no trailing data"));
    }
    Ok(result)
}

fn check_target(pin: &Pin, height: u64, bytes: &[u8]) -> io::Result<()> {
    if proposal(pin, bytes)?.height != height {
        return Err(invalid("wrong target height"));
    }
    Ok(())
}

fn keys(roster: &Roster) -> io::Result<Vec<VerifyingKey>> {
    let mut result = Vec::new();
    for raw in roster.chunks_exact(32) {
        let key = VerifyingKey::from_bytes(raw.try_into().unwrap())
            .map_err(|_| invalid("invalid validator key"))?;
        if key.is_weak() || result.contains(&key) {
            return Err(invalid("weak or duplicate validator key"));
        }
        result.push(key);
    }
    Ok(result)
}

fn message(round: u64, phase: Phase, target: &[u8]) -> Vec<u8> {
    [DOMAIN, &round.to_be_bytes(), &[phase as u8], target].concat()
}

fn verify_qc(
    path: &Path,
    roster: &Roster,
    target: &[u8],
    expected: Phase,
    allowed_round: impl FnOnce(u64) -> bool,
    mismatch: &'static str,
) -> io::Result<u64> {
    let data = bounded(path, QC_DOMAIN.len() + 9 + 4 * 65)?;
    let mut rest = data
        .strip_prefix(QC_DOMAIN)
        .ok_or_else(|| invalid("wrong QC domain"))?;
    let round = u64::from_be_bytes(array(&mut rest)?);
    if take(&mut rest, 1)? != [expected as u8] || !allowed_round(round) {
        return Err(invalid(mismatch));
    }
    if !matches!(rest.len(), 195 | 260) {
        return Err(invalid("expected three or four complete QC shares"));
    }
    let keys = keys(roster)?;
    let msg = message(round, expected, target);
    let mut last = None;
    for share in rest.chunks_exact(65) {
        let id = share[0] as usize;
        if id >= keys.len() || last.is_some_and(|n| n >= id) {
            return Err(invalid("unknown, repeated or unordered QC signer"));
        }
        let sig = Signature::from_bytes(share[1..].try_into().unwrap());
        keys[id]
            .verify_strict(&msg, &sig)
            .map_err(|_| invalid("invalid QC signature"))?;
        last = Some(id);
    }
    Ok(round)
}

#[derive(Clone, Copy)]
enum Step {
    Voted(Phase, u8),
    Closed,
}

struct State {
    id: u8,
    pin: Pin,
    roster: Roster,
    candidates: [Vec<u8>; 2],
    // Only the current step may be retried. Older steps are irrevocably closed.
    latest: Option<(u64, Step)>,
    locked: Option<(u64, u8)>,
}

impl State {
    fn signing_key(&self, node: &Path) -> io::Result<SigningKey> {
        let seed = fixed(&node.join("seed"), "expected 32-byte validator seed")?;
        let key = SigningKey::from_bytes(&seed);
        if keys(&self.roster)?.get(self.id as usize) != Some(&key.verifying_key()) {
            return Err(invalid("wrong round signing key"));
        }
        Ok(key)
    }

    fn validate(&self, height: u64) -> io::Result<()> {
        if self.id >= 4 || self.candidates[0] == self.candidates[1] {
            return Err(invalid("expected registered ID and distinct candidates"));
        }
        for target in &self.candidates {
            check_target(&self.pin, height, target)?;
        }
        // Fail closed on impossible combinations of step and lock.
        let consistent = match (self.latest, self.locked) {
            (Some((r, Step::Voted(Phase::Precommit, id))), lock) => lock == Some((r, id)),
            (Some((r, Step::Voted(Phase::Prevote, _))), Some((l, _))) => l < r,
            (Some((r, Step::Closed)), Some((l, _))) => l <= r,
            (None, Some(_)) => false,
            _ => true,
        };
        if !consistent {
            return Err(invalid("inconsistent round state"));
        }
        Ok(())
    }

    // The only mutable state is a single binary snapshot, replaced under a
    // separate, stable lock file. Candidate references are indices 0 and 1.
    fn encode(&self) -> Vec<u8> {
        let mut data = STATE_DOMAIN.to_vec();
        data.push(self.id);
        data.extend(self.pin);
        data.extend(self.roster);
        for bytes in &self.candidates {
            data.extend((bytes.len() as u16).to_be_bytes());
            data.extend(bytes);
        }
        match self.latest {
            None => data.push(0),
            Some((r, step)) => {
                match step {
                    Step::Closed => data.push(3),
                    Step::Voted(p, id) => data.extend([1 + p as u8, id]),
                }
                data.extend(r.to_be_bytes());
            }
        }
        if let Some((r, id)) = self.locked {
            data.extend([1, id]);
            data.extend(r.to_be_bytes());
        } else {
            data.push(0);
        }
        data
    }

    fn read(node: &Path) -> io::Result<(Self, SigningKey)> {
        let signed = bounded(&node.join("round.state"), 2 * MAX_TARGET + 320)?;
        let end = signed
            .len()
            .checked_sub(64)
            .ok_or_else(|| invalid("truncated round state"))?;
        let (bytes, raw_signature) = signed.split_at(end);
        let state = Self::decode(bytes)?;
        let key = state.signing_key(node)?;
        let signature = Signature::from_bytes(raw_signature.try_into().unwrap());
        key.verifying_key()
            .verify_strict(bytes, &signature)
            .map_err(|_| invalid("invalid round state signature"))?;
        state.validate(1)?;
        Ok((state, key))
    }

    fn decode(bytes: &[u8]) -> io::Result<Self> {
        let mut rest = bytes
            .strip_prefix(STATE_DOMAIN)
            .ok_or_else(|| invalid("wrong state domain"))?;
        let id = take(&mut rest, 1)?[0];
        let pin = array(&mut rest)?;
        let roster = array(&mut rest)?;
        let mut target = || {
            let size = u16::from_be_bytes(array(&mut rest)?) as usize;
            if size > MAX_TARGET {
                return Err(invalid("oversized stored target"));
            }
            Ok(take(&mut rest, size)?.to_vec())
        };
        let candidates = [target()?, target()?];
        let index = |rest: &mut &[u8]| match take(rest, 1)?[0] {
            id @ 0..=1 => Ok(id),
            _ => Err(invalid("invalid candidate index")),
        };
        let latest = match array(&mut rest)? {
            [0] => None,
            [tag @ 1..=3] => {
                let step = match tag {
                    1 => Step::Voted(Phase::Prevote, index(&mut rest)?),
                    2 => Step::Voted(Phase::Precommit, index(&mut rest)?),
                    _ => Step::Closed,
                };
                Some((u64::from_be_bytes(array(&mut rest)?), step))
            }
            _ => return Err(invalid("invalid stored step")),
        };
        let locked = match array(&mut rest)? {
            [0] => None,
            [1] => {
                let id = index(&mut rest)?;
                Some((u64::from_be_bytes(array(&mut rest)?), id))
            }
            _ => return Err(invalid("invalid stored lock")),
        };
        if !rest.is_empty() {
            return Err(invalid("trailing round state"));
        }
        Ok(Self {
            id,
            pin,
            roster,
            candidates,
            latest,
            locked,
        })
    }

    fn persist(&self, node: &Path, key: &SigningKey, init: bool) -> io::Result<()> {
        let path = node.join("round.state");
        let mut snapshot = self.encode();
        snapshot.extend(key.sign(&snapshot).to_bytes());
        let pending = staged(&path, &snapshot)?;
        pending.as_file().sync_all()?;
        if init {
            pending.persist_noclobber(path)?;
        } else {
            pending.persist(path)?;
        }
        File::open(node)?.sync_all()
    }

    fn close(&mut self, round: u64) -> io::Result<()> {
        if self.latest.is_some_and(|(r, _)| r > round) {
            return Err(invalid("backwards timeout"));
        }
        self.latest = Some((round, Step::Closed));
        Ok(())
    }

    fn advance(
        &mut self,
        round: u64,
        phase: Phase,
        target: &[u8],
        qc: Option<&Path>,
    ) -> io::Result<()> {
        let candidate = self
            .candidates
            .iter()
            .position(|t| t == target)
            .ok_or_else(|| invalid("unapproved target"))? as u8;
        if let Some((r, step)) = self.latest {
            if round < r {
                return Err(invalid("backwards vote"));
            }
            if round == r {
                match step {
                    Step::Closed => return Err(invalid("round closed by timeout")),
                    Step::Voted(p, _) if phase < p => return Err(invalid("backwards vote")),
                    Step::Voted(p, id) if phase == p && id != candidate => {
                        return Err(invalid("conflicting vote"))
                    }
                    _ => {}
                }
            }
        }
        match phase {
            Phase::Prevote => {
                let changing = self.locked.filter(|(_, id)| *id != candidate);
                if let Some(file) = qc {
                    verify_qc(
                        file,
                        &self.roster,
                        target,
                        Phase::Prevote,
                        |r| r < round && changing.is_none_or(|(l, _)| l < r),
                        LOCKED,
                    )?;
                } else if changing.is_some() {
                    return Err(invalid(LOCKED));
                }
                // A justified prevote alone does not discard the old lock.
            }
            Phase::Precommit => {
                verify_qc(
                    qc.ok_or_else(|| invalid(PRECOMMIT))?,
                    &self.roster,
                    target,
                    Phase::Prevote,
                    |r| r == round,
                    PRECOMMIT,
                )?;
                self.locked = Some((round, candidate));
            }
        }
        self.latest = Some((round, Step::Voted(phase, candidate)));
        Ok(())
    }
}

fn lock(node: &Path) -> io::Result<File> {
    let file = File::options()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(node.join("round.lock"))?;
    file.lock()?;
    Ok(file)
}

fn candidates(node: &Path) -> io::Result<[Vec<u8>; 2]> {
    Ok([
        bounded(&node.join("candidate-1.target"), MAX_TARGET)?,
        bounded(&node.join("candidate-2.target"), MAX_TARGET)?,
    ])
}

fn initial(node: &Path, id: u64, pin: Pin, roster: &Path) -> io::Result<State> {
    let state = State {
        id: id.try_into().map_err(|_| invalid("unknown validator"))?,
        pin,
        roster: fixed(roster, "expected four validator public keys")?,
        candidates: candidates(node)?,
        latest: None,
        locked: None,
    };
    state.validate(1)?;
    Ok(state)
}

fn initialize(node: &Path, id: u64, pin: Pin, roster: &Path) -> io::Result<()> {
    let _guard = lock(node)?;
    if node.join("series.state").try_exists()? {
        return Err(invalid("node already enrolled for multi-height signing"));
    }
    let state = initial(node, id, pin, roster)?;
    state.persist(node, &state.signing_key(node)?, true)
}

fn vote(
    node: &Path,
    round: u64,
    phase: Phase,
    target: &Path,
    qc: &OsStr,
    out: &Path,
) -> io::Result<()> {
    let _guard = lock(node)?;
    let (mut state, key) = State::read(node)?;
    let target = bounded(target, MAX_TARGET)?;
    let qc = (qc != "-").then(|| Path::new(qc));
    state.advance(round, phase, &target, qc)?;
    state.persist(node, &key, false)?;
    let mut share = vec![state.id];
    share.extend(key.sign(&message(round, phase, &target)).to_bytes());
    staged(out, &share)?.persist_noclobber(out)?;
    Ok(())
}

fn timeout(node: &Path, round: u64) -> io::Result<()> {
    let _guard = lock(node)?;
    let (mut state, key) = State::read(node)?;
    state.close(round)?;
    state.persist(node, &key, false)
}

pub(super) fn run(args: &[OsString]) -> io::Result<()> {
    match args {
        [cmd, node, id, value, roster] if cmd == "round-init" =>
            initialize(node.as_ref(), number(id)?, pin(value)?, roster.as_ref()),
        [cmd, node, r, p, target, qc, out] if cmd == "round-vote" =>
            vote(node.as_ref(), number(r)?, phase(p)?, target.as_ref(), qc, out.as_ref()),
        [cmd, node, r] if cmd == "round-timeout" => timeout(node.as_ref(), number(r)?),
        [cmd, roster, value, r, p, target, qc] if cmd == "round-check" => {
            let roster = fixed(roster.as_ref(), "expected four validator public keys")?;
            let target = bounded(target.as_ref(), MAX_TARGET)?;
            check_target(&pin(value)?, 1, &target)?;
            let round = number(r)?;
            verify_qc(qc.as_ref(), &roster, &target, phase(p)?, |n| n == round,
                      "QC round or phase mismatch").map(|_| ())
        }
        _ => Err(invalid("usage: round-init NODE ID PIN_HEX ROSTER_FILE | round-vote NODE ROUND PHASE TARGET_FILE JUSTIFICATION_FILE_OR_DASH NEW_SHARE | round-timeout NODE ROUND | round-check ROSTER_FILE PIN_HEX ROUND PHASE TARGET_FILE QC_FILE")),
    }
}

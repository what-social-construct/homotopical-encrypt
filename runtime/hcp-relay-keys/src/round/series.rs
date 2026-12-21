//! Multi-height safety state, with a separate durable rollback witness.
//! Before publishing a ballot, write and sync a signed guard intent, then
//! the complete node snapshot, then the guard's committed signature token.
//! Recovery only rolls forward the exact intent from its named predecessor.
use super::*;
use std::fs;
use std::path::PathBuf;

const SNAPSHOT: &[u8] = b"VERTRA_SERIES_STATE_V1";
const PREPARE: &[u8] = b"VERTRA_SERIES_PREPARE_V1";
const MAX_IMAGE: usize = 3 * MAX_TARGET + 512;
const MISMATCH: &str = "series rollback guard mismatch";
type Token = [u8; 64];

pub(crate) fn reserved(bytes: &[u8]) -> bool {
    bytes.starts_with(SNAPSHOT) || bytes.starts_with(PREPARE)
}

struct Series {
    state: State,
    // Exact parent target, retained for idempotent advance retries.
    chosen: Vec<u8>,
}

impl Series {
    fn height(&self) -> io::Result<u64> {
        Ok(proposal(&self.state.pin, &self.state.candidates[0])?.height)
    }

    fn validate(&self) -> io::Result<()> {
        let [one, two] = &self.state.candidates;
        let a = proposal(&self.state.pin, one)?;
        let b = proposal(&self.state.pin, two)?;
        self.state.validate(a.height)?;
        if a.parent != b.parent || a.before != b.before {
            return Err(invalid("candidates require the same predecessor"));
        }
        if a.height == 1 && self.chosen.is_empty() {
            return Ok(());
        }
        let parent = proposal(&self.state.pin, &self.chosen)?;
        if parent.height.checked_add(1) != Some(a.height)
            || parent.block != a.parent
            || parent.after != a.before
        {
            return Err(invalid("candidate height or predecessor mismatch"));
        }
        Ok(())
    }

    fn advance(
        &mut self,
        node: &Path,
        prevote: &Path,
        precommit: &Path,
        file: &Path,
    ) -> io::Result<()> {
        let chosen = bounded(file, MAX_TARGET)?;
        let retry = !self.chosen.is_empty() && self.chosen == chosen;
        if !retry && !self.state.candidates.contains(&chosen) {
            return Err(invalid("unapproved parent target"));
        }
        let r = verify_qc(
            prevote,
            &self.state.roster,
            &chosen,
            Phase::Prevote,
            |_| true,
            "expected parent prevote QC",
        )?;
        verify_qc(
            precommit,
            &self.state.roster,
            &chosen,
            Phase::Precommit,
            |s| r == s,
            "parent QC round or phase mismatch",
        )?;
        let next = candidates(node)?;
        if retry {
            if next != self.state.candidates {
                return Err(invalid("advance retry changed candidates"));
            }
            // Even after a new vote or timeout, a retry must not clear it.
            return Ok(());
        }
        self.chosen = chosen;
        self.state.candidates = next;
        self.state.latest = None;
        self.state.locked = None;
        self.validate()
    }

    fn status(&self) -> io::Result<()> {
        let (round, step, candidate) = match self.state.latest {
            None => (None, "idle", None),
            Some((r, Step::Closed)) => (Some(r), "closed", None),
            Some((r, Step::Voted(p, id))) => (
                Some(r),
                if p == Phase::Prevote {
                    "prevote"
                } else {
                    "precommit"
                },
                Some(id),
            ),
        };
        let integer = |value: Option<u64>| value.map_or_else(|| "null".into(), |v| v.to_string());
        let label = |id: Option<u8>| integer(id.map(|i| u64::from(i) + 1));
        println!(
            concat!(
                "{{\"id\":{},\"height\":{},\"round\":{},\"step\":\"{}\",\"candidate\":{},",
                "\"locked_round\":{},\"locked_candidate\":{}}}"
            ),
            self.state.id,
            self.height()?,
            integer(round),
            step,
            label(candidate),
            integer(self.state.locked.map(|(r, _)| r)),
            label(self.state.locked.map(|(_, id)| id))
        );
        Ok(())
    }
}

fn optional(file: &Path, limit: usize) -> io::Result<Option<Vec<u8>>> {
    match bounded(file, limit) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

fn durable(dir: &Path, name: &str, bytes: &[u8]) -> io::Result<()> {
    let path = dir.join(name);
    let next = staged(&path, bytes)?;
    next.as_file().sync_all()?;
    next.persist(path)?;
    File::open(dir)?.sync_all()
}

fn signed(key: &SigningKey, mut body: Vec<u8>) -> Vec<u8> {
    body.extend(key.sign(&body).to_bytes());
    body
}

fn authenticated<'a>(
    key: &SigningKey,
    bytes: &'a [u8],
    prefix: &[u8],
) -> io::Result<(&'a [u8], Token)> {
    let end = bytes
        .len()
        .checked_sub(64)
        .ok_or_else(|| invalid(MISMATCH))?;
    let (body, raw) = bytes.split_at(end);
    let token: Token = raw.try_into().unwrap();
    key.verifying_key()
        .verify_strict(body, &Signature::from_bytes(&token))
        .map_err(|_| invalid(MISMATCH))?;
    Ok((
        body.strip_prefix(prefix).ok_or_else(|| invalid(MISMATCH))?,
        token,
    ))
}

struct Storage {
    node: PathBuf,
    guard: PathBuf,
    key: SigningKey,
    _node_lock: File,
    _guard_lock: File,
}

impl Storage {
    fn open(node: &OsStr, guard: &OsStr) -> io::Result<Self> {
        let node = fs::canonicalize(node)?;
        let guard = fs::canonicalize(guard)?;
        if node.starts_with(&guard) || guard.starts_with(&node) {
            return Err(invalid("guard and node directories must be disjoint"));
        }
        // Cooperating calls take the same two stable locks, never the
        // replaceable state files. Do not mix single- and multi-height stores.
        let node_lock = lock(&node)?;
        if node.join("round.state").try_exists()? {
            return Err(invalid("node already enrolled for single-height signing"));
        }
        let guard_lock = File::options()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(guard.join("series.lock"))?;
        guard_lock.lock()?;
        let seed = fixed(&node.join("seed"), "expected 32-byte validator seed")?;
        Ok(Self {
            node,
            guard,
            key: SigningKey::from_bytes(&seed),
            _node_lock: node_lock,
            _guard_lock: guard_lock,
        })
    }

    // The guard location is part of the authenticated identity, so moving
    // a copied witness to another directory is not a way to rebind a node.
    fn prefix(&self) -> Vec<u8> {
        let path = self.guard.as_os_str().as_encoded_bytes();
        [SNAPSHOT, &(path.len() as u64).to_be_bytes(), path].concat()
    }

    fn image(&self, series: &Series) -> Vec<u8> {
        let mut body = self.prefix();
        body.extend((series.chosen.len() as u16).to_be_bytes());
        body.extend(&series.chosen);
        body.extend(series.state.encode());
        signed(&self.key, body)
    }

    fn decode(&self, bytes: &[u8]) -> io::Result<(Series, Token)> {
        let (mut body, token) = authenticated(&self.key, bytes, &self.prefix())?;
        let size = u16::from_be_bytes(array(&mut body)?) as usize;
        if size > MAX_TARGET {
            return Err(invalid("oversized stored parent"));
        }
        let chosen = take(&mut body, size)?.to_vec();
        let state = State::decode(body)?;
        if keys(&state.roster)?.get(state.id as usize) != Some(&self.key.verifying_key()) {
            return Err(invalid("wrong series signing key"));
        }
        let series = Series { state, chosen };
        series.validate()?;
        Ok((series, token))
    }

    fn prepare(&self, previous: Option<Token>, image: &[u8]) -> Vec<u8> {
        let mut bytes = PREPARE.to_vec();
        bytes.push(u8::from(previous.is_some()));
        if let Some(token) = previous {
            bytes.extend(token);
        }
        bytes.extend(image);
        signed(&self.key, bytes)
    }

    fn finish(&self, image: &[u8], token: &Token) -> io::Result<()> {
        durable(&self.node, "series.state", image)?;
        durable(&self.guard, "series.guard", token)
    }

    fn persist(&self, series: &Series, previous: Option<Token>) -> io::Result<()> {
        let image = self.image(series);
        let (_, token) = self.decode(&image)?;
        if Some(token) == previous {
            // An exact retry may follow a crash just before the guard's
            // directory sync. Confirm durability again before signing.
            return File::open(&self.guard)?.sync_all();
        }
        durable(&self.guard, "series.guard", &self.prepare(previous, &image))?;
        self.finish(&image, &token)
    }

    fn load(&self) -> io::Result<Option<(Series, Token)>> {
        let max = MAX_IMAGE + self.prefix().len();
        let image = optional(&self.node.join("series.state"), max)?;
        let guard = optional(&self.guard.join("series.guard"), max + 192)?;
        let current = image.as_deref().map(|raw| self.decode(raw)).transpose()?;
        let Some(guard) = guard else {
            return if current.is_none() {
                Ok(None)
            } else {
                Err(invalid(MISMATCH))
            };
        };
        if guard.len() == 64 {
            return match current {
                Some((state, token)) if token[..] == guard => Ok(Some((state, token))),
                _ => Err(invalid(MISMATCH)),
            };
        }
        // Only a signed, incomplete update can explain two different versions.
        // During enrollment only, the predecessor is absence on both sides.
        let (mut rest, _) = authenticated(&self.key, &guard, PREPARE)?;
        let old = match array(&mut rest)? {
            [0] => None,
            [1] => Some(array(&mut rest)?),
            _ => return Err(invalid(MISMATCH)),
        };
        let next = self.decode(rest)?;
        let installed = current.map(|(_, token)| token);
        if installed != old && installed != Some(next.1) {
            return Err(invalid(MISMATCH));
        }
        self.finish(rest, &next.1)?;
        Ok(Some(next))
    }

    fn required(&self) -> io::Result<(Series, Token)> {
        self.load()?
            .ok_or_else(|| invalid("series signer not initialized"))
    }
}

pub(crate) fn run(args: &[OsString]) -> io::Result<()> {
    match args {
        [cmd, node, id, value, roster, guard, dirs @ ..] if cmd == "series-init" && dirs.len() <= 1 => {
            let store = Storage::open(node, guard)?;
            let dir = dirs.first().map(Path::new).unwrap_or(&store.node);
            let state = initial(dir, number(id)?, pin(value)?, roster.as_ref())?;
            if let Some((prior, _)) = store.load()? {
                if prior.height()? != 1 || prior.state.id != state.id || prior.state.pin != state.pin
                    || prior.state.roster != state.roster || prior.state.candidates != state.candidates {
                    return Err(invalid("series already initialized with different inputs"));
                }
                return Ok(());
            }
            store.persist(&Series { state, chosen: Vec::new() }, None)
        }
        [cmd, node, guard, pv, pc, target, dirs @ ..] if cmd == "series-advance" && dirs.len() <= 2 => {
            let store = Storage::open(node, guard)?;
            let dir = dirs.first().map(Path::new).unwrap_or(&store.node);
            let (mut series, token) = store.required()?;
            if let [_, expected_id] = dirs {
                if number(expected_id)? != u64::from(series.state.id) {
                    return Err(invalid("wrong series signer ID"));
                }
            }
            series.advance(dir, pv.as_ref(), pc.as_ref(), target.as_ref())?;
            store.persist(&series, Some(token))
        }
        [cmd, node, guard, r, p, file, qc, out] if cmd == "series-vote" => {
            let store = Storage::open(node, guard)?;
            let (mut series, token) = store.required()?;
            let (r, p) = (number(r)?, phase(p)?);
            let target = bounded(file.as_ref(), MAX_TARGET)?;
            series.state.advance(r, p, &target, (qc != "-").then(|| Path::new(qc)))?;
            store.persist(&series, Some(token))?;
            let mut share = vec![series.state.id];
            share.extend(store.key.sign(&message(r, p, &target)).to_bytes());
            staged(out.as_ref(), &share)?.persist_noclobber(Path::new(out))?;
            Ok(())
        }
        [cmd, node, guard, h, r] if cmd == "series-timeout" => {
            let store = Storage::open(node, guard)?;
            let (mut series, token) = store.required()?;
            // Check and close under the same locks. A delayed timer from a
            // previous height must never close a round at the new height.
            if series.height()? != number(h)? {
                return Err(invalid("timeout for a different height"));
            }
            series.state.close(number(r)?)?;
            store.persist(&series, Some(token))
        }
        [cmd, node, guard, inputs @ ..] if cmd == "series-status" && matches!(inputs.len(), 0 | 4) => {
            let store = Storage::open(node, guard)?;
            let (series, _) = store.required()?;
            if let [value, roster, a, b] = inputs {
                let expected = fixed(roster.as_ref(), "expected four validator public keys")?;
                if series.state.pin != pin(value)? || series.state.roster != expected
                    || series.state.candidates[0] != bounded(a.as_ref(), MAX_TARGET)?
                    || series.state.candidates[1] != bounded(b.as_ref(), MAX_TARGET)? {
                    return Err(invalid("series configuration mismatch"));
                }
            }
            series.status()
        }
        [cmd, roster, value, h, r, p, file, qc] if cmd == "series-check" => {
            let roster = fixed(roster.as_ref(), "expected four validator public keys")?;
            let target = bounded(file.as_ref(), MAX_TARGET)?;
            check_target(&pin(value)?, number(h)?, &target)?;
            let round = number(r)?;
            verify_qc(qc.as_ref(), &roster, &target, phase(p)?, |n| n == round,
                      "QC round or phase mismatch").map(|_| ())
        }
        _ => Err(invalid("usage: series-init NODE ID PIN_HEX ROSTER_FILE GUARD_DIR [CANDIDATE_DIR] | series-advance NODE GUARD_DIR PREVOTE_QC PRECOMMIT_QC CHOSEN_TARGET_FILE [CANDIDATE_DIR [EXPECTED_ID]] | series-vote NODE GUARD_DIR ROUND PHASE TARGET_FILE QC_OR_DASH NEW_SHARE | series-timeout NODE GUARD_DIR HEIGHT ROUND | series-status NODE GUARD_DIR [PIN_HEX ROSTER_FILE TARGET1 TARGET2] | series-check ROSTER_FILE PIN_HEX HEIGHT ROUND PHASE TARGET_FILE QC_FILE")),
    }
}

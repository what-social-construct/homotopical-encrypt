//! Exercise separate signer processes and independently construct the wire bytes.
use ed25519_dalek::{Signature, Signer, SigningKey};
use std::fs;
use std::process::{Command, Output, Stdio};
use tempfile::TempDir;

const BIN: &str = env!("CARGO_BIN_EXE_hcp-relay-keys");
const PIN: &str = "1111111111111111111111111111111111111111111111111111111111111111";
const INIT: &[&str] = &["round-init", "node", "1", PIN, "roster"];

fn key(id: u8) -> SigningKey {
    SigningKey::from_bytes(&[id + 1; 32])
}

fn target(block: u8, round: &[u8], judgment: u8) -> Vec<u8> {
    proposal(block, block + 1, block + 2, &[1], round, judgment)
}

fn proposal(
    block: u8,
    parent: u8,
    before: u8,
    height: &[u8],
    round: &[u8],
    judgment: u8,
) -> Vec<u8> {
    let mut bytes = b"HODGE_VOTE_TARGET_V1".to_vec();
    let mut frame = |field: &[u8]| {
        for byte in field {
            bytes.extend([1, *byte]);
        }
        bytes.push(0);
    };
    frame(&[0x11; 32]);
    frame(&[1]);
    frame(height);
    frame(round);
    frame(&[]);
    frame(&[block; 32]);
    frame(&[parent; 32]);
    frame(&[before; 32]);
    for n in 3..8 {
        frame(&[block + n; 32]);
    }
    frame(&[judgment]);
    bytes
}

fn message(round: u64, phase: u8, target: &[u8]) -> Vec<u8> {
    let mut bytes = b"VERTRA_ROUND_V1".to_vec();
    bytes.extend(round.to_be_bytes());
    bytes.push(phase);
    bytes.extend(target);
    bytes
}

fn certificate(round: u64, phase: u8, target: &[u8], members: &[u8]) -> Vec<u8> {
    let mut qc = b"VERTRA_QC_V1".to_vec();
    qc.extend(round.to_be_bytes());
    qc.push(phase);
    for &id in members {
        qc.push(id);
        qc.extend(key(id).sign(&message(round, phase, target)).to_bytes());
    }
    qc
}

struct Fixture(TempDir);

impl Fixture {
    fn new() -> Self {
        let env = Self(tempfile::tempdir().unwrap());
        fs::create_dir(env.0.path().join("node")).unwrap();
        env.write("node/seed", key(1).to_bytes());
        let roster: Vec<u8> = (0..4)
            .flat_map(|i| key(i).verifying_key().to_bytes())
            .collect();
        env.write("roster", roster);
        // Exercise both empty and multi-digit original proposal rounds.
        env.write("a", target(20, &[], 2));
        env.write("b", target(40, &[0, 1], 2));
        env.write("node/candidate-1.target", env.read("a"));
        env.write("node/candidate-2.target", env.read("b"));
        env
    }
    fn read(&self, path: &str) -> Vec<u8> {
        fs::read(self.0.path().join(path)).unwrap()
    }
    fn write(&self, path: &str, bytes: impl AsRef<[u8]>) {
        fs::write(self.0.path().join(path), bytes).unwrap();
    }
    fn command(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(self.0.path())
            .args(args)
            .stderr(Stdio::piped());
        cmd
    }
    fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }
    fn pass(&self, args: &[&str]) {
        let out = self.run(args);
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stdout.is_empty());
    }
    fn reject(&self, args: &[&str], error: &str) {
        let out = self.run(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        let msg = String::from_utf8_lossy(&out.stderr);
        assert!(msg.contains(error), "{args:?}: {msg}");
    }
    fn qc(&self, file: &str, round: u64, phase: u8, name: &str) {
        self.write(
            file,
            certificate(round, phase, &self.read(name), &[0, 2, 3]),
        );
    }
    fn check_share(&self, name: &str, round: u64, phase: u8, candidate: &str) {
        let share = self.read(name);
        assert_eq!(share[0], 1);
        let sig = Signature::from_slice(&share[1..]).unwrap();
        key(1)
            .verifying_key()
            .verify_strict(&message(round, phase, &self.read(candidate)), &sig)
            .unwrap();
    }
}

#[test]
fn enrollment_requires_two_canonical_candidates_and_freezes_inputs() {
    let env = Fixture::new();
    let candidate = "node/candidate-2.target";
    let valid = env.read("b");
    let mut wrong_pin = valid.clone();
    wrong_pin[b"HODGE_VOTE_TARGET_V1".len() + 1] ^= 1;
    let mut bad_frame = valid.clone();
    bad_frame[b"HODGE_VOTE_TARGET_V1".len()] = 3;
    let mut wrong_height = valid.clone();
    wrong_height[b"HODGE_VOTE_TARGET_V1".len() + 65 + 3 + 1] = 2;
    for bad in [
        env.read("a"),
        wrong_pin,
        bad_frame,
        wrong_height,
        target(40, &[1, 0], 2),
        target(40, &[], 1),
        [valid.as_slice(), &[0]].concat(),
        valid[..100].to_vec(),
    ] {
        env.write(candidate, bad);
        env.reject(INIT, "hcp-relay-keys:");
        assert!(!env.0.path().join("node/round.state").exists());
    }
    env.write(candidate, valid);
    let roster = env.read("roster");
    env.write("roster", roster[..32].repeat(4));
    env.reject(INIT, "duplicate validator key");
    env.write("roster", &roster);
    env.pass(INIT);
    env.write(candidate, target(50, &[], 2));
    env.reject(INIT, "exists");
    env.reject(
        &["round-vote", "node", "0", "prevote", candidate, "-", "bad"],
        "unapproved target",
    );
    env.write("roster", [0; 128]);
    env.pass(&["round-vote", "node", "0", "prevote", "b", "-", "share"]);
    env.check_share("share", 0, 0, "b");
    env.write("msg", message(1, 0, &env.read("a")));
    env.reject(&["sign", "node/seed", "msg", "bad"], "journaled");
    env.write("public", key(1).verifying_key().to_bytes());
    env.reject(
        &["vote", "node/seed", "public", "msg", "slot", "bad"],
        "Expected a canonical vote target",
    );
    assert!(!env.0.path().join("bad").exists());
}

#[test]
fn structurally_valid_changes_to_the_round_or_lock_fail_authentication() {
    let env = Fixture::new();
    env.pass(INIT);
    env.qc("a0", 0, 0, "a");
    env.pass(&["round-vote", "node", "0", "precommit", "a", "a0", "lock"]);
    env.pass(&["round-timeout", "node", "0"]);
    let snapshot = env.read("node/round.state");
    let end = snapshot.len() - 64;
    env.write("body", &snapshot[..end]);
    env.reject(&["sign", "node/seed", "body", "forged"], "journaled");
    // Last 10 bytes of the body are the lock tag, candidate index and round.
    // The preceding byte is the low byte of the last closed round.
    for index in [end - 9, end - 11] {
        let mut changed = snapshot.clone();
        changed[index] ^= 1;
        env.write("node/round.state", &changed);
        env.reject(
            &["round-timeout", "node", "2"],
            "invalid round state signature",
        );
        env.reject(
            &["round-vote", "node", "2", "prevote", "b", "-", "bad"],
            "invalid round state signature",
        );
        assert_eq!(env.read("node/round.state"), changed);
    }
    assert!(!env.0.path().join("bad").exists());
}

#[test]
fn qc_checks_every_share_and_all_outer_coordinates() {
    let env = Fixture::new();
    let check = ["round-check", "roster", PIN, "17", "precommit", "b", "qc"];
    let b = env.read("b");
    for members in [&[0, 1, 2][..], &[0, 1, 2, 3]] {
        env.write("qc", certificate(17, 1, &b, members));
        env.pass(&check);
    }
    for members in [&[0, 2][..], &[0, 1, 1], &[1, 0, 2], &[0, 1, 4]] {
        env.write("qc", certificate(17, 1, &b, members));
        env.reject(&check, "QC");
    }
    for (r, p) in [(17, 0), (18, 1)] {
        env.qc("qc", r, p, "b");
        env.reject(&check, "QC round or phase mismatch");
    }
    env.qc("qc", 17, 1, "a");
    env.reject(&check, "invalid QC signature");
    let mut qc = certificate(17, 1, &b, &[0, 1, 2, 3]);
    *qc.last_mut().unwrap() ^= 1;
    env.write("qc", &qc);
    env.reject(&check, "invalid QC signature");
    qc.pop();
    env.write("qc", qc);
    env.reject(&check, "complete QC shares");
    env.write("qc", b"VERTRA_QC_V1");
    env.reject(&check, "truncated");
}

#[test]
fn lock_survives_failed_output_timeout_and_justified_prevote() {
    let env = Fixture::new();
    env.pass(INIT);
    env.qc("a0", 0, 0, "a");
    env.qc("b0", 0, 0, "b");
    env.qc("b1", 1, 0, "b");
    env.qc("b2", 2, 0, "b");
    env.qc("a1", 1, 0, "a");
    env.qc("commit1", 1, 1, "b");
    env.pass(&["round-vote", "node", "0", "prevote", "a", "-", "first"]);
    env.reject(
        &["round-vote", "node", "0", "precommit", "a", "-", "x"],
        "same-round",
    );
    env.reject(
        &["round-vote", "node", "0", "precommit", "a", "a1", "x"],
        "same-round",
    );
    // Output publication fails, but the signing slot and lock must already exist.
    env.reject(
        &["round-vote", "node", "0", "precommit", "a", "a0", "first"],
        "exists",
    );
    env.check_share("first", 0, 0, "a");
    env.reject(
        &["round-vote", "node", "0", "precommit", "b", "b0", "x"],
        "conflicting vote",
    );
    env.pass(&["round-vote", "node", "0", "precommit", "a", "a0", "retry"]);
    env.check_share("retry", 0, 1, "a");
    env.reject(
        &["round-vote", "node", "0", "prevote", "a", "-", "x"],
        "backwards vote",
    );
    env.pass(&["round-timeout", "node", "0"]);
    env.reject(
        &["round-vote", "node", "0", "precommit", "a", "a0", "x"],
        "round closed by timeout",
    );
    let closed = env.read("node/round.state");
    for file in ["-", "b0", "b2", "commit1"] {
        env.reject(
            &["round-vote", "node", "2", "prevote", "b", file, "x"],
            "intervening prevote QC",
        );
    }
    env.reject(
        &["round-vote", "node", "2", "prevote", "b", "a1", "x"],
        "invalid QC signature",
    );
    assert_eq!(env.read("node/round.state"), closed);
    env.pass(&["round-vote", "node", "2", "prevote", "b", "b1", "unlock"]);
    env.check_share("unlock", 2, 0, "b");
    env.pass(&["round-timeout", "node", "2"]);
    env.reject(&["round-timeout", "node", "1"], "backwards timeout");
    env.reject(
        &["round-vote", "node", "1", "prevote", "a", "-", "x"],
        "backwards vote",
    );
    env.reject(
        &["round-vote", "node", "3", "prevote", "b", "-", "x"],
        "locked",
    );
    env.pass(&["round-vote", "node", "3", "prevote", "a", "-", "prior-lock"]);
    env.qc("b4", 4, 0, "b");
    env.pass(&[
        "round-vote",
        "node",
        "4",
        "precommit",
        "b",
        "b4",
        "relocked",
    ]);
    env.reject(
        &["round-vote", "node", "5", "prevote", "a", "-", "x"],
        "locked",
    );
    env.pass(&["round-vote", "node", "5", "prevote", "b", "-", "new-lock"]);
    assert!(!env.0.path().join("x").exists());
}

#[test]
fn concurrent_processes_choose_one_value_and_retry_after_restart() {
    let env = Fixture::new();
    env.pass(INIT);
    let spawn = |candidate| {
        env.command(&[
            "round-vote",
            "node",
            "7",
            "prevote",
            candidate,
            "-",
            candidate_output(candidate),
        ])
        .spawn()
        .unwrap()
    };
    let first = spawn("a");
    let second = spawn("b");
    let a = first.wait_with_output().unwrap();
    let b = second.wait_with_output().unwrap();
    assert_ne!(a.status.success(), b.status.success());
    let (winner, loser) = if a.status.success() {
        ("a", "b")
    } else {
        ("b", "a")
    };
    env.pass(&["round-vote", "node", "7", "prevote", winner, "-", "retry"]);
    assert_eq!(env.read(candidate_output(winner)), env.read("retry"));
    env.reject(
        &["round-vote", "node", "7", "prevote", loser, "-", "lost"],
        "conflicting vote",
    );
    let state = env.read("node/round.state");
    env.write("node/round.state", &state[..state.len() - 1]);
    env.reject(
        &["round-vote", "node", "8", "prevote", winner, "-", "lost"],
        "truncated",
    );
    assert!(!env.0.path().join("lost").exists());
}

fn candidate_output(candidate: &str) -> &'static str {
    if candidate == "a" {
        "a.vote"
    } else {
        "b.vote"
    }
}

#[path = "round/series.rs"]
mod series;

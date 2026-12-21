use super::*;

const INIT_SERIES: &[&str] = &["series-init", "node", "1", PIN, "roster", "guard"];
const STATUS: &[&str] = &["series-status", "node", "guard"];
const ADVANCE: &[&str] = &["series-advance", "node", "guard", "pv", "pc", "a", "next"];
const STATE: &str = "node/series.state";
const GUARD: &str = "guard/series.guard";
const MISMATCH: &str = "series rollback guard mismatch";

fn fixture() -> Fixture {
    let env = Fixture::new();
    for path in ["guard", "next"] {
        fs::create_dir(env.0.path().join(path)).unwrap();
    }
    env.write("b", proposal(40, 21, 22, &[1], &[], 2));
    env.write("node/candidate-2.target", env.read("b"));
    env.qc("pv", 8, 0, "a");
    env.qc("pc", 8, 1, "a");
    children(&env, 20, 23, &[2]);
    env
}

fn children(env: &Fixture, parent: u8, before: u8, height: &[u8]) {
    for id in 1..=2 {
        env.write(
            &format!("next/candidate-{id}.target"),
            proposal(50 + id, parent, before, height, &[], 2),
        );
    }
}

fn status(env: &Fixture) -> String {
    let result = env.run(STATUS);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap().trim().to_owned()
}

#[test]
fn retries_preserve_reservations_and_only_certification_starts_a_new_height() {
    let env = fixture();
    env.pass(INIT_SERIES);
    assert_eq!(
        status(&env),
        r#"{"id":1,"height":1,"round":null,"step":"idle","candidate":null,"locked_round":null,"locked_candidate":null}"#
    );
    env.reject(super::INIT, "multi-height");
    env.pass(&[
        "series-vote",
        "node",
        "guard",
        "8",
        "precommit",
        "a",
        "pv",
        "first",
    ]);
    env.check_share("first", 8, 1, "a");
    env.pass(&["series-timeout", "node", "guard", "1", "8"]);
    let locked = env.read(STATE);
    env.pass(INIT_SERIES);
    assert_eq!(env.read(STATE), locked);
    assert_eq!(
        status(&env),
        r#"{"id":1,"height":1,"round":8,"step":"closed","candidate":null,"locked_round":8,"locked_candidate":1}"#
    );
    env.reject(
        &[
            "series-vote",
            "node",
            "guard",
            "9",
            "prevote",
            "b",
            "-",
            "bad",
        ],
        "locked",
    );

    for (parent, before, height) in [(40, 23, 2), (20, 43, 2), (20, 23, 3)] {
        children(&env, parent, before, &[height]);
        env.reject(ADVANCE, "candidate height or predecessor mismatch");
    }
    children(&env, 20, 23, &[2]);
    env.qc("pc", 7, 1, "a");
    env.reject(ADVANCE, "parent QC round or phase mismatch");
    env.qc("pc", 8, 1, "b");
    env.reject(ADVANCE, "invalid QC signature");
    assert_eq!(env.read(STATE), locked);
    env.qc("pc", 8, 1, "a");
    env.pass(ADVANCE);
    assert_eq!(
        status(&env),
        r#"{"id":1,"height":2,"round":null,"step":"idle","candidate":null,"locked_round":null,"locked_candidate":null}"#
    );
    env.reject(
        &[
            "series-vote",
            "node",
            "guard",
            "0",
            "prevote",
            "a",
            "-",
            "bad",
        ],
        "unapproved target",
    );
    env.pass(&[
        "series-vote",
        "node",
        "guard",
        "0",
        "prevote",
        "next/candidate-2.target",
        "-",
        "second",
    ]);
    env.check_share("second", 0, 0, "next/candidate-2.target");
    let reserved = env.read(STATE);
    env.pass(ADVANCE);
    assert_eq!(
        status(&env),
        r#"{"id":1,"height":2,"round":0,"step":"prevote","candidate":2,"locked_round":null,"locked_candidate":null}"#
    );
    children(&env, 40, 43, &[2]);
    env.reject(ADVANCE, "advance retry changed candidates");
    env.reject(INIT_SERIES, "already initialized");
    assert_eq!(env.read(STATE), reserved);
    assert!(!env.0.path().join("bad").exists());
}

#[test]
fn wrong_signer_and_stale_timeout_leave_both_stores_unchanged() {
    let env = fixture();
    env.pass(INIT_SERIES);
    let snapshot = || [env.read(STATE), env.read(GUARD)];
    let before = snapshot();
    env.reject(&[ADVANCE, &["0"]].concat(), "wrong series signer ID");
    assert_eq!(snapshot(), before);
    env.pass(&[ADVANCE, &["1"]].concat());
    let advanced = snapshot();
    env.reject(
        &["series-timeout", "node", "guard", "1", "99"],
        "timeout for a different height",
    );
    assert_eq!(snapshot(), advanced);
    env.pass(&["series-timeout", "node", "guard", "2", "0"]);
    assert!(status(&env).contains("\"step\":\"closed\""));
}

#[test]
fn detects_either_side_rolling_back_disappearing_or_relocating() {
    let env = fixture();
    env.pass(INIT_SERIES);
    let old = [env.read(STATE), env.read(GUARD)];
    env.pass(&["series-timeout", "node", "guard", "1", "0"]);
    for (path, stale) in [STATE, GUARD].into_iter().zip(old) {
        let good = env.read(path);
        env.write(path, stale);
        env.reject(STATUS, MISMATCH);
        env.reject(INIT_SERIES, MISMATCH);
        fs::remove_file(env.0.path().join(path)).unwrap();
        env.reject(STATUS, MISMATCH);
        env.reject(INIT_SERIES, MISMATCH);
        env.write(path, good);
        assert!(status(&env).contains("\"step\":\"closed\""));
    }
    fs::create_dir(env.0.path().join("different")).unwrap();
    env.write("different/series.guard", env.read(GUARD));
    env.reject(&["series-status", "node", "different"], MISMATCH);
    env.reject(&["series-status", "node", "node"], "disjoint");
}

fn prepare(prior: Option<&[u8]>, image: &[u8]) -> Vec<u8> {
    let mut record = b"VERTRA_SERIES_PREPARE_V1".to_vec();
    record.push(u8::from(prior.is_some()));
    if let Some(token) = prior {
        record.extend(token);
    }
    record.extend(image);
    record.extend(key(1).sign(&record).to_bytes());
    record
}

#[test]
fn survives_interruption_on_either_side_of_snapshot_replacement() {
    let env = fixture();
    env.pass(INIT_SERIES);
    let init = env.read(STATE);
    let origin = env.read(GUARD);
    env.write(GUARD, prepare(None, &init));
    fs::remove_file(env.0.path().join(STATE)).unwrap();
    env.pass(INIT_SERIES);
    assert_eq!(env.read(STATE), init);
    assert_eq!(env.read(GUARD), origin);
    env.reject(
        &[
            "series-vote",
            "node",
            "guard",
            "1",
            "prevote",
            "a",
            "-",
            "a",
        ],
        "exists",
    );
    let reserved = env.read(STATE);
    let token = env.read(GUARD);
    let intent = prepare(Some(&origin), &reserved);
    for snapshot in [&init, &reserved] {
        env.write(STATE, snapshot);
        env.write(GUARD, &intent);
        env.reject(
            &[
                "series-vote",
                "node",
                "guard",
                "1",
                "prevote",
                "b",
                "-",
                "bad",
            ],
            "conflicting",
        );
        assert_eq!(env.read(STATE), reserved);
        assert_eq!(env.read(GUARD), token);
    }
    env.pass(&[
        "series-vote",
        "node",
        "guard",
        "1",
        "prevote",
        "a",
        "-",
        "retry",
    ]);
    env.check_share("retry", 1, 0, "a");
    env.pass(&["series-timeout", "node", "guard", "1", "1"]);
    env.write(GUARD, &intent);
    env.reject(STATUS, MISMATCH); // A valid old preparation cannot displace a newer state.
    for msg in [&reserved, &intent] {
        env.write("msg", msg);
        env.reject(&["sign", "node/seed", "msg", "bad"], "journaled");
    }
}

#[test]
fn stages_candidates_without_touching_live_files_and_supports_multibyte_heights() {
    let env = fixture();
    env.write("next/candidate-1.target", env.read("a"));
    env.write("next/candidate-2.target", env.read("b"));
    env.write("node/candidate-1.target", b"not admitted");
    env.pass(&["series-init", "node", "1", PIN, "roster", "guard", "next"]);
    assert_eq!(env.read("node/candidate-1.target"), b"not admitted");
    children(&env, 20, 23, &[2]);
    for id in 1..=2 {
        let name = format!("candidate-{id}.target");
        env.write(&format!("node/{name}"), env.read(&format!("next/{name}")));
    }
    env.pass(&ADVANCE[..6]);
    let check = [
        "series-check",
        "roster",
        PIN,
        "256",
        "0",
        "prevote",
        "block",
        "qc",
    ];
    env.write("block", proposal(100, 11, 12, &[0, 1], &[], 2));
    env.qc("qc", 0, 0, "block");
    env.pass(&check);
    env.reject(
        &["round-check", "roster", PIN, "0", "prevote", "block", "qc"],
        "wrong target height",
    );
    for invalid in [vec![], vec![1], vec![0, 1, 0], vec![1; 9]] {
        env.write("block", proposal(100, 11, 12, &invalid, &[], 2));
        env.qc("qc", 0, 0, "block");
        env.reject(&check, "height");
    }
}

#[test]
fn checked_status_binds_the_ordered_candidate_pair_and_roster() {
    let env = fixture();
    env.pass(INIT_SERIES);
    let mut args = ["series-status", "node", "guard", PIN, "roster", "a", "b"];
    let first = env.run(&args);
    assert!(first.status.success());
    assert_eq!(first.stdout, env.run(STATUS).stdout);
    args.swap(5, 6);
    env.reject(&args, "series configuration mismatch");
    args.swap(5, 6);
    args[3] = "2222222222222222222222222222222222222222222222222222222222222222";
    env.reject(&args, "series configuration mismatch");
    args[3] = PIN;
    env.write("roster", [0; 128]);
    env.reject(&args, "series configuration mismatch");
}

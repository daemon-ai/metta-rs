//! Portable s-expr atomspace persistence (`MettaRunner::save_space`/`load_space`):
//! a snapshot of `&self` (including grounded numbers) reloads into a fresh runner
//! and reproduces query results -- the basis for the CLI's `--save`/`--load`.

use metta_rs_runner::{MettaRunner, SnapshotFormat};

fn temp_path(name: &str) -> std::path::PathBuf {
    let mut p = std::env::temp_dir();
    p.push(format!("metta_rs_runner_{}_{}.metta", name, std::process::id()));
    p
}

#[test]
fn sexpr_space_roundtrip_with_grounded() {
    let path = temp_path("persist");

    // Runner 1: populate `&self` with symbolic facts AND a grounded number, snapshot.
    let r1 = MettaRunner::tiered(None);
    r1.run_source("(parent tom bob)\n(parent bob ann)\n(age tom 40)\n");
    let saved = r1.save_space(&path).expect("save_space");
    assert!(saved >= 3, "expected >= 3 atoms saved, got {saved}");

    // Runner 2 (fresh): load the snapshot, then query it.
    let r2 = MettaRunner::tiered(None);
    let loaded = r2.load_space(&path).expect("load_space");
    assert_eq!(loaded, saved, "load count should match save count");

    let run = r2.run_source(
        "!(match &self (parent $x ann) $x)\n!(match &self (age tom $a) $a)\n",
    );
    assert!(run.error.is_none(), "query error: {:?}", run.error);
    assert_eq!(run.groups.len(), 2);
    assert_eq!(
        run.groups[0].iter().map(|a| a.to_string()).collect::<Vec<_>>(),
        vec!["bob".to_string()],
        "(parent $x ann) should reload to bob"
    );
    assert_eq!(
        run.groups[1].iter().map(|a| a.to_string()).collect::<Vec<_>>(),
        vec!["40".to_string()],
        "the grounded number 40 must round-trip through the s-expr snapshot"
    );

    let _ = std::fs::remove_file(&path);
}

#[test]
fn snapshot_prefers_binary_and_falls_back_to_sexpr() {
    fn query_one(runner: &MettaRunner, q: &str) -> Vec<String> {
        let run = runner.run_source(q);
        assert!(run.error.is_none(), "query error: {:?}", run.error);
        run.groups[0].iter().map(|a| a.to_string()).collect()
    }

    // Grounded-free space -> fast binary `.paths`.
    let bin = temp_path("snap_bin");
    let r1 = MettaRunner::tiered(None);
    r1.run_source("(parent tom bob)\n(parent bob ann)\n");
    assert_eq!(r1.save_snapshot(&bin).unwrap(), SnapshotFormat::Paths);
    let r2 = MettaRunner::tiered(None);
    assert_eq!(r2.load_snapshot(&bin).unwrap(), SnapshotFormat::Paths);
    assert_eq!(query_one(&r2, "!(match &self (parent $x ann) $x)\n"), vec!["bob".to_string()]);
    let _ = std::fs::remove_file(&bin);

    // Grounded atom present -> automatic s-expr fallback (still round-trips).
    let sx = temp_path("snap_sexpr");
    let r3 = MettaRunner::tiered(None);
    r3.run_source("(age tom 40)\n");
    assert_eq!(r3.save_snapshot(&sx).unwrap(), SnapshotFormat::Sexpr);
    let r4 = MettaRunner::tiered(None);
    assert_eq!(r4.load_snapshot(&sx).unwrap(), SnapshotFormat::Sexpr);
    assert_eq!(query_one(&r4, "!(match &self (age tom $a) $a)\n"), vec!["40".to_string()]);
    let _ = std::fs::remove_file(&sx);
}

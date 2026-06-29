//! On-disk persistence of the MORK atomspace: the binary `.paths` snapshot
//! (`MorkStore::save_paths`/`load_paths`) round-trips a grounded-free store, and
//! declines (errors) a store with grounded atoms (whose values live only in the
//! in-memory registry, so the trie bytes alone do not round-trip).

use hyperon_atom::Atom;
use metta_rs::MorkStore;

/// Sorted string forms of the *ground* atoms (no variables): `codec::decode`
/// freshens stored variable names non-deterministically, so variable atoms are
/// compared by count, not by string.
fn ground_strings(store: &MorkStore, ns: u64) -> Vec<String> {
    let mut v: Vec<String> = store
        .atoms_in(ns)
        .unwrap()
        .into_iter()
        .map(|(a, _)| a.to_string())
        .filter(|s| !s.contains('$'))
        .collect();
    v.sort();
    v
}

#[test]
fn paths_roundtrip_grounded_free() {
    let ns = 0u64;
    let atoms = vec![
        Atom::expr([Atom::sym("parent"), Atom::sym("tom"), Atom::sym("bob")]),
        Atom::expr([Atom::sym("parent"), Atom::sym("bob"), Atom::sym("ann")]),
        // A duplicate (multiset): stored as a distinct occurrence, must survive.
        Atom::expr([Atom::sym("parent"), Atom::sym("bob"), Atom::sym("ann")]),
        // A variable-bearing (grounded-free) atom: persists structurally.
        Atom::expr([Atom::sym("rule"), Atom::var("x"), Atom::var("y")]),
        Atom::sym("standalone"),
    ];
    let mut store = MorkStore::new();
    for a in &atoms {
        store.add(ns, a).unwrap();
    }
    let before_count = store.atoms_in(ns).unwrap().len();
    let before = ground_strings(&store, ns);

    // save -> load into a fresh store.
    let mut buf: Vec<u8> = Vec::new();
    store.save_paths(&mut buf).expect("save_paths grounded-free store");
    assert!(!buf.is_empty(), "snapshot should not be empty");

    let mut restored = MorkStore::new();
    restored.load_paths(&buf[..]).expect("load_paths");
    let after_count = restored.atoms_in(ns).unwrap().len();
    let after = ground_strings(&restored, ns);

    assert_eq!(before_count, after_count, "multiset size (incl. duplicate + var atom) preserved");
    assert_eq!(before, after, "ground atoms must survive the .paths round-trip");
    // The duplicate `(parent bob ann)` must appear twice on both sides.
    assert_eq!(
        after.iter().filter(|s| s.contains("bob") && s.contains("ann")).count(),
        2,
        "the duplicated fact is preserved as a multiset"
    );

    // A post-load add must not collide with a restored occurrence (next_occurrence
    // was advanced past the maximum restored id).
    restored.add(ns, &Atom::sym("standalone")).unwrap();
    assert_eq!(
        restored.atoms_in(ns).unwrap().iter().filter(|(a, _)| *a == Atom::sym("standalone")).count(),
        2,
        "a second `standalone` is a distinct occurrence after load"
    );
}

#[test]
fn save_paths_declines_grounded() {
    let mut store = MorkStore::new();
    // A grounded number: its value lives in the registry, not the trie bytes.
    store.add(0, &Atom::expr([Atom::sym("age"), Atom::sym("tom"), Atom::value(40i64)])).unwrap();
    assert!(store.has_grounded(), "store should report grounded atoms present");

    let mut buf: Vec<u8> = Vec::new();
    let err = store.save_paths(&mut buf).expect_err("must decline a grounded store");
    assert!(
        err.to_string().contains("grounded"),
        "error should explain the grounded-atom limitation, got: {err}"
    );
}

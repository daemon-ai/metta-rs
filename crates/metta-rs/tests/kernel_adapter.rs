//! Phase 10.2a: MORK-level tests for the embeddable kernel adapter, driven on
//! the real `mork` kernel. Hyperon-independent except the codec-bridge case.
//! Only built with the `reducer` feature.
#![cfg(feature = "reducer")]

use std::time::{Duration, Instant};

use hyperon_atom::Atom;
use metta_rs::codec;
use metta_rs::grounded::GroundedRegistry;
use metta_rs::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace};
use metta_rs::kernel_adapter::Budget;

fn edge(a: &str, b: &str) -> Vec<u8> {
    expr(&[&symbol("e"), &symbol(a), &symbol(b)])
}

/// `(p a)` + exec `(, (p $x)) -> (, (q $x))` rewrites to `(q a)`.
#[test]
fn single_rewrite() {
    let mut k = KernelSpace::new();
    k.insert_encoded(&expr(&[&symbol("p"), &symbol("a")]));

    let pat = expr(&[&symbol("p"), &new_var()]);
    let tpl = expr(&[&symbol("q"), &var_ref(0)]);
    let rec = exec(&symbol("p0"), &[&pat], &[&tpl]);
    k.insert_encoded(&rec);

    let stats = k.run(&Budget::unbounded());
    assert!(!stats.panicked);
    assert_eq!(stats.fired, 1);
    assert!(k.contains(&expr(&[&symbol("q"), &symbol("a")])), "expected (q a)");
    assert!(!k.contains(&rec), "exec record consumed");
}

/// Multi-pattern join + shared-variable unify + write-back in the real kernel.
#[test]
fn transitive_closure() {
    let mut k = KernelSpace::new();
    for (a, b) in [("1", "2"), ("2", "3"), ("3", "4")] {
        k.insert_encoded(&edge(a, b));
    }
    // variables across the record: $x=0, $y=1, $z=2.
    let f1 = expr(&[&symbol("e"), &new_var(), &new_var()]); // (e $x $y)
    let f2 = expr(&[&symbol("e"), &var_ref(1), &new_var()]); // (e $y $z)
    let tpl = expr(&[&symbol("e"), &var_ref(0), &var_ref(2)]); // (e $x $z)

    let mut last = 0;
    for _ in 0..10 {
        k.insert_encoded(&exec(&symbol("c"), &[&f1, &f2], &[&tpl]));
        let stats = k.run(&Budget::unbounded());
        assert!(!stats.panicked);
        let now = k.paths().len();
        if now == last {
            break;
        }
        last = now;
    }

    let expected = [("1", "2"), ("2", "3"), ("3", "4"), ("1", "3"), ("2", "4"), ("1", "4")];
    for (a, b) in expected {
        assert!(k.contains(&edge(a, b)), "missing closure edge (e {a} {b})");
    }
    assert_eq!(k.paths().len(), expected.len(), "no spurious edges; exec consumed");
}

/// Repeated firing builds nested successor terms (template construction).
#[test]
fn counter_machine() {
    let mut k = KernelSpace::new();
    k.insert_encoded(&expr(&[&symbol("count"), &symbol("z")]));

    let pat = expr(&[&symbol("count"), &new_var()]);
    let tpl = expr(&[&symbol("count"), &expr(&[&symbol("s"), &var_ref(0)])]);

    for _ in 0..3 {
        k.insert_encoded(&exec(&symbol("c"), &[&pat], &[&tpl]));
        assert!(!k.run(&Budget::unbounded()).panicked);
    }

    let s3 = expr(&[
        &symbol("count"),
        &expr(&[&symbol("s"), &expr(&[&symbol("s"), &expr(&[&symbol("s"), &symbol("z")])])]),
    ]);
    assert!(k.contains(&s3), "expected (count (s (s (s z))))");
}

/// A step budget fires exactly `max_steps` records; a passed deadline fires none.
#[test]
fn budget_is_respected() {
    let mut k = KernelSpace::new();
    // Three no-op execs (pattern matches nothing), distinct loc.
    for loc in ["a", "b", "c"] {
        let pat = expr(&[&symbol("nothing"), &new_var()]);
        let tpl = expr(&[&symbol("nothing"), &var_ref(0)]);
        k.insert_encoded(&exec(&symbol(loc), &[&pat], &[&tpl]));
    }

    let stats = k.run(&Budget {
        max_steps: 2,
        max_results: usize::MAX,
        deadline: None,
    });
    assert_eq!(stats.fired, 2);
    assert!(stats.exhausted);

    // A deadline already in the past fires nothing.
    let stats = k.run(&Budget {
        max_steps: u64::MAX,
        max_results: usize::MAX,
        deadline: Some(Instant::now() - Duration::from_millis(1)),
    });
    assert_eq!(stats.fired, 0);
    assert!(stats.exhausted);
}

/// A malformed exec record must not abort the process; the arena stays usable.
#[test]
fn malformed_exec_does_not_abort() {
    let mut k = KernelSpace::new();
    // Pattern functor is `X`, not `,` -> the kernel rejects it (logged Err),
    // the record is consumed, and the process survives.
    let bad_pat = expr(&[&symbol("X"), &expr(&[&symbol("p"), &new_var()])]);
    let good_tpl = expr(&[&symbol("q"), &var_ref(0)]);
    k.insert_encoded(&exec(&symbol("bad"), &[], &[])); // empty conjunctions too
    k.insert_encoded(&expr(&[&symbol("exec"), &symbol("bad2"), &bad_pat, &good_tpl]));

    let stats = k.run(&Budget::unbounded());
    // We reached here: no process abort. (Whether it panicked-and-caught or was
    // rejected, the run returned.)
    let _ = stats;

    // The arena is still usable for a well-formed rewrite afterwards.
    k.insert_encoded(&expr(&[&symbol("p"), &symbol("a")]));
    let pat = expr(&[&symbol("p"), &new_var()]);
    let tpl = expr(&[&symbol("q"), &var_ref(0)]);
    k.insert_encoded(&exec(&symbol("ok"), &[&pat], &[&tpl]));
    assert!(!k.run(&Budget::unbounded()).panicked);
    assert!(k.contains(&expr(&[&symbol("q"), &symbol("a")])), "arena still usable");
}

/// Codec bridge: an `Atom` encoded by the codec rewrites in the kernel, and the
/// result decodes back to the expected `Atom`.
#[test]
fn codec_bridge_roundtrip() {
    let mut reg = GroundedRegistry::new();
    let mut k = KernelSpace::new();

    let source = Atom::expr([Atom::sym("p"), Atom::sym("a")]);
    let source_bytes = codec::encode(&source, &mut reg).unwrap().into_bytes();
    k.insert_encoded(&source_bytes);

    // (, (p $x)) -> (, (q $x))
    let pat = expr(&[&symbol("p"), &new_var()]);
    let tpl = expr(&[&symbol("q"), &var_ref(0)]);
    k.insert_encoded(&exec(&symbol("p0"), &[&pat], &[&tpl]));
    assert!(!k.run(&Budget::unbounded()).panicked);

    // Decode every stored path back to an Atom; the result must include (q a).
    let decoded: Vec<Atom> = k
        .paths()
        .iter()
        .filter_map(|p| codec::decode(p, &reg).ok())
        .collect();
    let expected = Atom::expr([Atom::sym("q"), Atom::sym("a")]);
    assert!(
        decoded.iter().any(|a| *a == expected),
        "decoded results {decoded:?} missing (q a)"
    );
}

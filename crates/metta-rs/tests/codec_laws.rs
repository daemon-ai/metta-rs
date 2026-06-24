//! Codec laws: round-trip (modulo alpha-renaming) and injectivity, plus the
//! encoding-limit error path. Round-trip is the foundational correctness gate
//! for everything the MorkSpace stores.

use std::collections::HashMap;

use hyperon_atom::Atom;
use metta_rs::codec::{decode, encode, MAX_TAG_VALUE};
use metta_rs::grounded::GroundedRegistry;
use proptest::prelude::*;

/// Canonical string with variables renamed in first-occurrence order, so
/// alpha-equivalent atoms compare equal.
fn canonical(atom: &Atom) -> String {
    fn go(atom: &Atom, map: &mut HashMap<String, usize>, next: &mut usize) -> String {
        match atom {
            Atom::Symbol(s) => format!("s:{}", s.name()),
            Atom::Variable(v) => {
                let idx = *map.entry(v.name()).or_insert_with(|| {
                    let i = *next;
                    *next += 1;
                    i
                });
                format!("$v{idx}")
            }
            Atom::Grounded(_) => format!("g:{atom}"),
            Atom::Expression(e) => {
                let parts: Vec<String> = e.children().iter().map(|c| go(c, map, next)).collect();
                format!("({})", parts.join(" "))
            }
        }
    }
    let mut map = HashMap::new();
    let mut next = 0;
    go(atom, &mut map, &mut next)
}

fn roundtrip(atom: &Atom) -> Atom {
    let mut reg = GroundedRegistry::new();
    let encoded = encode(atom, &mut reg).expect("encode");
    decode(encoded.as_bytes(), &reg).expect("decode")
}

// Bounded recursive atom strategy within the MORK encoding limits.
fn atom_strategy() -> impl Strategy<Value = Atom> {
    let leaf = prop_oneof![
        prop::sample::select(vec!["A", "B", "foo", "bar", "="]).prop_map(Atom::sym),
        prop::sample::select(vec!["x", "y", "z"]).prop_map(Atom::var),
        any::<i64>().prop_map(Atom::value),
    ];
    leaf.prop_recursive(4, 32, 4, |inner| {
        prop::collection::vec(inner, 0..=4).prop_map(Atom::expr)
    })
}

proptest! {
    #[test]
    fn roundtrip_is_alpha_equivalent(atom in atom_strategy()) {
        prop_assert_eq!(canonical(&roundtrip(&atom)), canonical(&atom));
    }
}

#[test]
fn distinct_variable_structure_encodes_differently() {
    let mut reg = GroundedRegistry::new();
    let pxx = encode(&Atom::expr([Atom::sym("p"), Atom::var("x"), Atom::var("x")]), &mut reg).unwrap();
    let pxy = encode(&Atom::expr([Atom::sym("p"), Atom::var("x"), Atom::var("y")]), &mut reg).unwrap();
    assert_ne!(pxx, pxy, "(p $x $x) must not encode like (p $x $y)");
}

#[test]
fn grounded_atoms_get_per_instance_identity() {
    // Grounded atoms are no longer deduped: each registration is a distinct
    // identity, so equal-by-value groundeds encode to different ids. This is
    // required to keep mutable groundeds (e.g. State) independent.
    let mut reg = GroundedRegistry::new();
    let a = encode(&Atom::value(42i64), &mut reg).unwrap();
    let b = encode(&Atom::value(42i64), &mut reg).unwrap();
    assert_ne!(a, b, "distinct grounded registrations must have distinct identity");
    // Each still round-trips to an equal atom.
    assert_eq!(decode(a.as_bytes(), &reg).unwrap(), Atom::value(42i64));
    assert_eq!(decode(b.as_bytes(), &reg).unwrap(), Atom::value(42i64));
}

#[test]
fn oversize_symbol_is_unsupported_not_truncated() {
    let mut reg = GroundedRegistry::new();
    let big = "s".repeat(MAX_TAG_VALUE + 1);
    let err = encode(&Atom::sym(big), &mut reg).unwrap_err();
    assert!(matches!(err, metta_rs::MorkError::UnsupportedEncoding { .. }));
}

#[test]
fn oversize_arity_is_unsupported() {
    let mut reg = GroundedRegistry::new();
    let children: Vec<Atom> = (0..=MAX_TAG_VALUE).map(|i| Atom::sym(format!("c{i}"))).collect();
    let err = encode(&Atom::expr(children), &mut reg).unwrap_err();
    assert!(matches!(err, metta_rs::MorkError::UnsupportedEncoding { .. }));
}

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Fixed pure associative model fixture. The existing verified Rable modules
//! are actually emitted as an ELF, decoded in the x86 model and never started
//! as a host process. The BTreeMap/BTreeSet oracle supplies each exact packed
//! field independently, including single-survivor rehash positions.
use rable_logic::{Verdict, verify};
use rable_mir::{ModuleUnit, lower, resolve_modules};
use rable_semantics::{Outcome, Value, compare_model_return, execute, model_linux_elf};
use std::collections::{BTreeMap, BTreeSet};
use std::{fs, os::unix::fs::PermissionsExt};

const ROOT: &str = include_str!("../../../library/associative_model_probe.rb");
const MAP: &str = include_str!("../../../library/hash_map_model.rb");
const SET: &str = include_str!("../../../library/hash_set_model.rb");
type Cell = (&'static str, u32, u64);

fn put(map: &mut BTreeMap<u64, u64>, cap: usize, key: u64, value: u64) -> (u64, u64) {
    if let Some(old) = map.get_mut(&key) {
        let previous = *old;
        *old = value;
        (1, previous)
    } else if map.len() == cap {
        (2, 0)
    } else {
        assert!(map.insert(key, value).is_none());
        (0, 0)
    }
}
fn insert(set: &mut BTreeSet<u64>, cap: usize, key: u64) -> u64 {
    if set.contains(&key) {
        1
    } else if set.len() == cap {
        2
    } else {
        assert!(set.insert(key));
        0
    }
}
fn grow(cap: usize, next: usize, available: bool) -> (u64, usize) {
    if next <= cap || next > 4 {
        (1, cap)
    } else if !available {
        (2, cap)
    } else {
        (0, next)
    }
}
fn oracle() -> Vec<Cell> {
    let mut m = BTreeMap::new();
    let cap = 2;
    let (a, _) = put(&mut m, cap, 1, 11);
    let (b, _) = put(&mut m, cap, 3, 13);
    let (replacement, old) = put(&mut m, cap, 1, 31);
    let (full, _) = put(&mut m, cap, 5, 33);
    let removed = m.remove(&1);
    let survivor = m.get(&3).copied();
    let (denied, unchanged) = grow(cap, 4, false);
    assert_eq!(unchanged, cap);
    let (grown, new_cap) = grow(unchanged, 4, true);
    let (&key, &value) = m.first_key_value().unwrap();
    // Only one logical member survives; independent expected home/cursor
    // is unambiguous in an initially empty rehash destination.
    assert_eq!(m.len(), 1);
    assert_eq!(Some(value), survivor);
    let home = key % new_cap as u64;
    let map = [
        ("map insert", 2, a),
        ("map collided insert", 2, b),
        ("map replace", 2, replacement),
        ("map replaced previous", 4, old),
        ("map full absent", 2, full),
        ("map removed", 1, u64::from(removed.is_some())),
        ("map removed previous", 5, removed.unwrap()),
        ("map retained found", 1, u64::from(survivor.is_some())),
        ("map retained value", 4, survivor.unwrap()),
        ("map denied growth", 2, denied),
        ("map grown", 2, grown),
        ("map rehashed home", 3, home),
        ("map item key", 3, key),
        ("map next cursor", 3, home + 1),
        ("map item present", 1, u64::from(!m.is_empty())),
        ("map iteration exhausted present", 1, u64::from(m.len() > 1)),
    ];
    let mut s = BTreeSet::new();
    let c = insert(&mut s, cap, 0);
    let d = insert(&mut s, cap, 2);
    let duplicate = insert(&mut s, cap, 0);
    let set_full = insert(&mut s, cap, 4);
    let set_removed = s.remove(&0);
    let retained = s.contains(&2);
    let absent = s.contains(&0);
    let (set_denied, unchanged) = grow(cap, 4, false);
    let (set_grown, new_cap) = grow(unchanged, 4, true);
    let &member = s.first().unwrap();
    assert_eq!(s.len(), 1);
    let home = member % new_cap as u64;
    let set = [
        ("set insert", 2, c),
        ("set collided insert", 2, d),
        ("set duplicate", 2, duplicate),
        ("set full absent", 2, set_full),
        ("set removed", 1, u64::from(set_removed)),
        ("set retained", 1, u64::from(retained)),
        ("set removed remains member", 1, u64::from(absent)),
        ("set denied growth", 2, set_denied),
        ("set grown", 2, set_grown),
        ("set len", 2, s.len() as u64),
        ("set item key", 3, member),
        ("set next cursor", 3, home + 1),
        ("set item present", 1, u64::from(!s.is_empty())),
        ("set iteration exhausted present", 1, u64::from(s.len() > 1)),
    ];
    map.into_iter().chain(set).collect()
}

#[test]
fn associative_map_set_fixed_image_exact_decoded_packed_observations_without_launch() {
    let unit = |path: Vec<String>, text: &str, offset: usize| ModuleUnit {
        path,
        file: rable_syntax::parse_module(text).unwrap(),
        offset,
    };
    let root = unit(vec![], ROOT, 0);
    let map = unit(vec!["hash_map_model".into()], MAP, 100_000);
    let set = unit(vec!["hash_set_model".into()], SET, 200_000);
    let p = lower(&resolve_modules(&[root, map, set]).unwrap()).unwrap();
    let report = verify(&p);
    assert!(
        report.findings.iter().all(|f| f.verdict == Verdict::Proved),
        "{:?}",
        report
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    let token = report.verified.unwrap();
    assert_eq!(token.program(), &p);
    let cells = oracle();
    assert_eq!(cells.len(), 30);
    assert_eq!(cells.iter().map(|(_, width, _)| width).sum::<u32>(), 63);
    let mut expected = 0u64;
    for &(label, width, value) in &cells {
        assert!(width < 64 && value < (1u64 << width), "{label}");
        expected = expected
            .checked_mul(1u64 << width)
            .unwrap()
            .checked_add(value)
            .unwrap();
    }
    let mir = execute(&p, "main", &[], 1_000_000);
    assert_eq!(mir, Outcome::Returned(Value::U64(expected)));

    let dir = tempfile::tempdir().unwrap();
    let image = dir.path().join("model-only-associative");
    rable_codegen::emit_elf(&token, &image).unwrap();
    fs::set_permissions(&image, fs::Permissions::from_mode(0o400)).unwrap();
    let bytes = fs::read(&image).unwrap();
    assert!(bytes.starts_with(b"\x7fELF") && bytes.len() < 16 * 1024 * 1024);
    let decoded = model_linux_elf(&bytes, 1_000_000).unwrap();
    compare_model_return(&mir, &decoded).unwrap();
    assert_eq!(decoded.exit_arg, expected);
    assert_eq!(fs::read(&image).unwrap(), bytes);
    assert_eq!(
        fs::symlink_metadata(&image).unwrap().permissions().mode() & 0o7777,
        0o400
    );
    let mut actual = decoded.exit_arg;
    for &(label, width, value) in cells.iter().rev() {
        assert_eq!(actual & ((1u64 << width) - 1), value, "{label}");
        actual >>= width;
    }
    assert_eq!(actual, 0);
}

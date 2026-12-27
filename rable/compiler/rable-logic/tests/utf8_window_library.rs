//! Compare the source library with an independent standard UTF-8 oracle.
//! This is ordinary typed MIR evaluation, not native execution or String.
use rable_logic::{Verdict, verify};
use rable_mir::lower;
use rable_semantics::{Outcome, Value, execute};
use std::collections::BTreeMap;

const SOURCE: &str = include_str!("../../../library/text/utf8_window.rb");

fn prefix_key(bytes: &[u8]) -> (usize, u32) {
    (
        bytes.len(),
        bytes.iter().fold(0, |acc, &b| (acc << 8) | u32::from(b)),
    )
}
fn incomplete_prefixes() -> BTreeMap<(usize, u32), u64> {
    // Construct the exact set from the host's Unicode scalar encoder,
    // independently of the Rable lead-byte and continuation predicates.
    let mut valid = BTreeMap::new();
    for cp in 0..=0x10ffff {
        let Some(ch) = char::from_u32(cp) else {
            continue;
        };
        let mut storage = [0; 4];
        let full = ch.encode_utf8(&mut storage).as_bytes();
        for n in 1..full.len() {
            if let Some(previous) = valid.insert(prefix_key(&full[..n]), full.len() as u64) {
                assert_eq!(previous, full.len() as u64);
            }
        }
    }
    valid
}
fn oracle(bytes: [u8; 4], used: u64, prefixes: &BTreeMap<(usize, u32), u64>) -> (u64, u8) {
    if used > 4 {
        return (0, 4);
    }
    if used == 0 {
        return (0, 2);
    }
    let active = &bytes[..used as usize];
    for n in 1..=active.len() {
        if std::str::from_utf8(&active[..n]).is_ok_and(|s| s.chars().count() == 1) {
            return (n as u64, 0);
        }
    }
    match prefixes.get(&prefix_key(active)) {
        Some(&width) => (width, 1),
        None => (0, 3),
    }
}
#[test]
fn utf8_window_exact_verified_conditions_and_independent_oracle() {
    let source = rable_syntax::parse(SOURCE).unwrap();
    let p = lower(&source).unwrap();
    let report = verify(&p);
    assert!(
        report.verified.is_some(),
        "{:?}",
        report
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    assert!(report.findings.iter().all(|f| f.verdict == Verdict::Proved));
    let prefixes = incomplete_prefixes();
    let check = |bytes: [u8; 4], used: u64| {
        let (width, status) = oracle(bytes, used, &prefixes);
        let result = execute(
            &p,
            "utf8_window_boundary",
            &[
                Value::Array(bytes.into_iter().map(Value::U8).collect()),
                Value::U64(used),
            ],
            100_000,
        );
        assert_eq!(
            result,
            Outcome::Returned(Value::Record {
                name: "Utf8Boundary".into(),
                fields: vec![Value::U64(width), Value::U8(status)]
            }),
            "bytes={bytes:?}, used={used}"
        );
    };
    for a in 0..=255 {
        check([a, 255, 255, 255], 0);
        check([a, 0, 0, 0], 1);
        check([a, 255, 255, 255], 1);
    }
    for a in [
        0x7f, 0x80, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xed, 0xef, 0xf0, 0xf1, 0xf4, 0xf5,
    ] {
        for b in 0..=255 {
            check([a, b, 255, 255], 2);
        }
    }
    for cp in [
        0, 127, 128, 2047, 2048, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff, 0x1f4a9, 0x20ac,
    ] {
        let mut buf = [0xff; 4];
        let n = char::from_u32(cp).unwrap().encode_utf8(&mut buf).len();
        for used in 1..=4 {
            check(buf, used);
        }
        // Inactive bytes may be arbitrary; all active prefixes must keep
        // width. Replacing a required continuation with NUL must fail.
        for i in 1..n {
            let mut corrupted = buf;
            corrupted[i] = 0;
            check(corrupted, n as u64);
        }
    }
    for bytes in [
        [0xe0, 0x9f, 0xbf, 0xff],
        [0xed, 0xa0, 0x80, 0xff],
        [0xf0, 0x8f, 0xbf, 0xbf],
        [0xf4, 0x90, 0x80, 0x80],
        [0xf4, 0x8f, 0xbf, 0xbf],
        [0xf0, 0x9f, 0x92, 0xff],
    ] {
        for used in 0..=4 {
            check(bytes, used);
        }
    }
    // Invalid extents never accidentally decode even a valid lead.
    check([0; 4], 5);
    check([127; 4], u64::MAX);
}
#[test]
fn malformed_prefix_cannot_be_proved_as_incomplete() {
    let source = format!(
        "{SOURCE}\n{}",
        r#"
#[verified] #[total]
fn false_obligation()->u8 ensures{result==1}{
    let r:Utf8Boundary=utf8_window_boundary([224,159,0,0],2);
    return r.status;
}
"#
    );
    let p = lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let report = verify(&p);
    assert!(report.verified.is_none());
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        report.findings
    );
}

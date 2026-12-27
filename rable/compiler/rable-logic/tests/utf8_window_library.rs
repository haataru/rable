//! Compare the source library with an independent standard UTF-8 oracle.
//! This is ordinary typed MIR evaluation, not native execution or String.
use rable_logic::{Verdict, verify};
use rable_mir::lower;
use rable_semantics::{Outcome, Value, execute};
#[path = "../../rable-semantics/tests/support/utf8_window.rs"]
mod utf8_oracle;
use utf8_oracle::{CASES, incomplete_prefixes, oracle, scalar_oracle};

const SOURCE: &str = include_str!("../../../library/text/utf8_window.rb");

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

#[test]
fn utf8_scalar_window_verified_decode_matches_independent_chars() {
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
        let (width, status, scalar) = scalar_oracle(bytes, used, &prefixes);
        let args = [
            Value::Array(bytes.into_iter().map(Value::U8).collect()),
            Value::U64(used),
        ];
        assert_eq!(
            execute(&p, "utf8_window_decode", &args, 100_000),
            Outcome::Returned(Value::Record {
                name: "Utf8Scalar".into(),
                fields: vec![Value::U64(width), Value::U8(status), Value::U64(scalar)]
            }),
            "bytes={bytes:?}, used={used}"
        );
        assert_eq!(
            execute(&p, "utf8_window_boundary", &args, 100_000),
            Outcome::Returned(Value::Record {
                name: "Utf8Boundary".into(),
                fields: vec![Value::U64(width), Value::U8(status)]
            }),
            "decoder changes framing"
        );
    };
    // Same exact fixed 48 framing cases, now with actual Unicode values.
    for (bytes, used) in CASES {
        check(bytes, used);
    }
    // All possible single-byte values, invalid extents and ignored suffixes.
    for a in 0..=255 {
        check([a, 255, 255, 255], 0);
        check([a, 255, 255, 255], 1);
    }
    // Every possible second byte around each canonical lead boundary.
    for a in [
        0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5,
    ] {
        for b in 0..=255 {
            check([a, b, 255, 255], 2);
        }
    }
    // Standard scalar encoder supplies complete values and every active prefix,
    // including NUL, minimum/maximum widths and surrogate-gap edges.
    for cp in [
        0, 1, 127, 128, 129, 2047, 2048, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff, 0x20ac, 0x1f4a9,
    ] {
        let mut bytes = [0xff; 4];
        let width = char::from_u32(cp).unwrap().encode_utf8(&mut bytes).len();
        for used in 0..=4 {
            check(bytes, used);
        }
        for i in 1..width {
            for bad in [0, 127, 192, 255] {
                let mut wrong = bytes;
                wrong[i] = bad;
                check(wrong, width as u64);
            }
        }
        let mut suffix = bytes;
        for b in &mut suffix[width..] {
            *b = 0;
        }
        check(suffix, 4);
    }
    check([0; 4], u64::MAX);
}
#[test]
fn utf8_scalar_window_false_value_contract_is_refuted() {
    let source = format!(
        "{SOURCE}\n{}",
        r#"
#[verified] #[total]
fn false_obligation()->u64 ensures{result==1114110}{
    let r:Utf8Scalar=utf8_window_decode([244,143,191,191],4);
    return r.value;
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

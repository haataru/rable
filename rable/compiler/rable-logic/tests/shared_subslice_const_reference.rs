//! Cross-check the same pure specialized fixture with logic and the
//! independent concrete reference. No native emission or host operations.
use rable_logic::{Verdict, verify};
use rable_mir::{decode_program, encode_program, lower};
use rable_semantics::{Outcome, Value, execute};

const SOURCE: &str = include_str!("../../rable-semantics/tests/fixtures/shared_subslice_const.rb");

#[test]
fn shared_subslice_const_contracts_and_reference_agree() {
    let source = rable_syntax::parse(SOURCE).unwrap();
    let original = lower(&source).unwrap();
    let p = decode_program(&encode_program(&original).unwrap()).unwrap();
    assert_eq!(p, original);
    // Admission binds the exact persisted typed graph, not separate source
    // metadata and not a successful example.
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
    let token = report.verified.as_ref().unwrap();
    assert_eq!(token.program(), &p);
    let cases = [
        ("i8", Value::I8(i8::MIN), Value::I8(i8::MAX)),
        ("i16", Value::I16(i16::MIN), Value::I16(i16::MAX)),
        ("i32", Value::I32(i32::MIN), Value::I32(i32::MAX)),
        ("i64", Value::I64(i64::MIN), Value::I64(i64::MAX)),
        ("u8", Value::U8(0), Value::U8(u8::MAX)),
        ("u16", Value::U16(0), Value::U16(u16::MAX)),
        ("u32", Value::U32(0), Value::U32(u32::MAX)),
        ("u64", Value::U64(0), Value::U64(u64::MAX)),
        ("bool", Value::Bool(false), Value::Bool(true)),
    ];
    let mut runs = 0;
    for (ty, lo, hi) in cases {
        for values in [
            vec![lo.clone(), hi.clone(), lo.clone(), hi.clone(), lo.clone()],
            vec![hi.clone(), lo.clone(), hi.clone(), lo.clone(), hi.clone()],
        ] {
            let input = Value::SharedSlice(values.clone());
            for name in [format!("select_{ty}"), format!("nested_{ty}")] {
                assert_eq!(
                    execute(token.program(), &name, std::slice::from_ref(&input), 5000),
                    Outcome::Returned(values[3].clone()),
                );
                runs += 1;
            }
            assert_eq!(
                execute(token.program(), &format!("overlap_{ty}"), &[input], 5000),
                Outcome::Returned(Value::Array(values[1..3].to_vec()))
            );
            runs += 1;
        }
    }
    let bools = Value::SharedSlice(vec![Value::Bool(true); 32]);
    assert_eq!(
        execute(token.program(), "empty_bool", &[bools], 5000),
        Outcome::Returned(Value::U64(0))
    );
    let empty = Value::SharedSlice(vec![]);
    assert_eq!(
        execute(token.program(), "empty_zero_bool", &[empty], 5000),
        Outcome::Returned(Value::U64(0))
    );
    runs += 2;
    eprintln!(
        "{} proved findings on {} concrete functions; {runs} independent reference calls",
        report.findings.len(),
        token.program().functions.len()
    );
}

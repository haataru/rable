//! Pure differential checks over specialized immutable shared windows.
//! Independent expected values are indexed in ordinary Rust input sequences;
//! no native emission, host I/O or proof inference.
use rable_mir::{Program, Statement, decode_program, encode_program};
use rable_semantics::{Outcome, Value, execute};

const SOURCE: &str = include_str!("fixtures/shared_subslice_const.rb");

fn program() -> Program {
    let source = rable_syntax::parse(SOURCE).expect("fixture syntax");
    rable_mir::lower(&source).expect("fixture MIR")
}

fn run(p: &Program, name: &str, values: &[Value]) -> Outcome {
    execute(p, name, &[Value::SharedSlice(values.to_vec())], 5000)
}

fn scalar_cases() -> Vec<(&'static str, Vec<Value>)> {
    use Value::*;
    vec![
        ("i8", vec![I8(i8::MIN), I8(i8::MAX), I8(0), I8(-1), I8(1)]),
        (
            "i16",
            vec![I16(i16::MIN), I16(i16::MAX), I16(0), I16(-1), I16(1)],
        ),
        (
            "i32",
            vec![I32(i32::MIN), I32(i32::MAX), I32(0), I32(-1), I32(1)],
        ),
        (
            "i64",
            vec![I64(i64::MIN), I64(i64::MAX), I64(0), I64(-1), I64(1)],
        ),
        ("u8", vec![U8(0), U8(u8::MAX), U8(1), U8(128), U8(127)]),
        (
            "u16",
            vec![U16(0), U16(u16::MAX), U16(1), U16(32768), U16(32767)],
        ),
        (
            "u32",
            vec![
                U32(0),
                U32(u32::MAX),
                U32(1),
                U32(1 << 31),
                U32((1 << 31) - 1),
            ],
        ),
        (
            "u64",
            vec![
                U64(0),
                U64(u64::MAX),
                U64(1),
                U64(1 << 63),
                U64((1 << 63) - 1),
            ],
        ),
        (
            "bool",
            vec![Bool(false), Bool(true), Bool(true), Bool(false), Bool(true)],
        ),
    ]
}

#[test]
fn all_scalar_widths_and_bool_match_exact_specialized_window_and_overlap() {
    let p = program();
    let replay = decode_program(&encode_program(&p).unwrap()).unwrap();
    assert_eq!(p, replay);
    for (ty, mut values) in scalar_cases() {
        for _ in 0..values.len() {
            for target in [&p, &replay] {
                for name in [format!("select_{ty}"), format!("nested_{ty}")] {
                    assert_eq!(
                        run(target, &name, &values),
                        Outcome::Returned(values[3].clone()),
                        "{name} {values:?}"
                    );
                }
                let name = format!("overlap_{ty}");
                assert_eq!(
                    run(target, &name, &values),
                    Outcome::Returned(Value::Array(values[1..3].to_vec())),
                    "{name} {values:?}"
                );
            }
            values.rotate_left(1);
        }
    }
}

fn call_target<'a>(p: &'a Program, name: &str) -> &'a str {
    let f = p.functions.iter().find(|f| f.name == name).unwrap();
    f.blocks
        .iter()
        .flat_map(|b| &b.statements)
        .find_map(|s| match s {
            Statement::Call { function, .. } => Some(function.as_str()),
            _ => None,
        })
        .unwrap()
}

#[test]
fn const_argument_identity_deduplicates_names_and_distinguishes_ordered_windows() {
    let p = program();
    assert_eq!(
        call_target(&p, "select_u16"),
        call_target(&p, "select_named_u16")
    );
    assert_ne!(
        call_target(&p, "select_u16"),
        call_target(&p, "select_other_u16")
    );
    assert_ne!(call_target(&p, "select_u16"), call_target(&p, "select_i16"));
    let values = [
        Value::U16(17),
        Value::U16(9),
        Value::U16(u16::MAX),
        Value::U16(0),
    ];
    assert_eq!(
        run(&p, "select_named_u16", &values),
        Outcome::Returned(Value::U16(0))
    );
    assert_eq!(
        run(&p, "select_other_u16", &values),
        Outcome::Returned(Value::U16(u16::MAX))
    );
    assert_eq!(p, program());
}

#[test]
fn maximum_const_and_parent_caps_and_empty_boundaries_are_independent() {
    let p = program();
    let mut values: Vec<_> = (0..64).map(Value::U64).collect();
    values[31] = Value::U64(u64::MAX);
    for len in [32, 64] {
        assert_eq!(
            run(&p, "maximum_const_u64", &values[..len]),
            Outcome::Returned(Value::U64(u64::MAX))
        );
    }
    assert!(matches!(
        run(&p, "maximum_const_u64", &values[..31]),
        Outcome::Trapped(_)
    ));
    values.push(Value::U64(0));
    assert!(matches!(
        run(&p, "maximum_const_u64", &values),
        Outcome::Trapped(_)
    ));

    let flags = vec![Value::Bool(true); 64];
    for len in [32, 64] {
        assert_eq!(
            run(&p, "empty_bool", &flags[..len]),
            Outcome::Returned(Value::U64(0))
        );
    }
    assert!(matches!(
        run(&p, "empty_bool", &flags[..31]),
        Outcome::Trapped(_)
    ));
    for len in [0, 1, 64] {
        assert_eq!(
            run(&p, "empty_zero_bool", &flags[..len]),
            Outcome::Returned(Value::U64(0))
        );
    }
    for (ty, values) in scalar_cases() {
        assert!(matches!(
            run(&p, &format!("select_{ty}"), &values[..3]),
            Outcome::Trapped(_)
        ));
        assert!(matches!(
            run(&p, &format!("nested_{ty}"), &values[..4]),
            Outcome::Trapped(_)
        ));
    }
}

#[test]
fn invalid_const_window_arguments_or_element_kinds_are_not_admitted_as_valid_reference_shape() {
    // Invalid const 33 is outside the specialization domain upstream.
    let bad = SOURCE.replace(
        "window::<u64,const 0,const 32,const 31>",
        "window::<u64,const 0,const 33,const 31>",
    );
    assert!(rable_mir::lower(&rable_syntax::parse(&bad).unwrap()).is_err());
    let p = program();
    // Wrong concrete element type is not silently reinterpreted even if
    // the scalar width and active shape happen to match.
    let wrong = vec![Value::I16(0); 5];
    assert!(matches!(run(&p, "select_u16", &wrong), Outcome::Trapped(_)));
    assert!(matches!(
        run(&p, "empty_bool", &vec![Value::U8(0); 32]),
        Outcome::Trapped(_)
    ));
}

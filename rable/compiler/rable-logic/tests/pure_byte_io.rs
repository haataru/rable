use rable_logic::{
    FiniteByteImageError, ProofNormalObservation, ProofReadOutcome, ProofValue,
    ProofWriteObservation, PureByteIoError, PureByteIoPathError, Verdict, verify_pure_byte_io,
};
use rable_mir::pure_byte_io::{Op, PureByteIo, lower_source};

const SOURCE: &str = include_str!("../../../examples/pure-byte-stdio/main.rb");

fn lower(source: &str) -> PureByteIo {
    lower_source(&rable_syntax::parse(source).unwrap()).unwrap()
}

#[test]
fn exact_typed_call_full_domain_and_reference() {
    let plan = lower(SOURCE);
    let calls: Vec<_> = plan
        .blocks()
        .iter()
        .flat_map(|b| &b.ops)
        .filter_map(|op| match op {
            Op::Call {
                dest,
                input,
                helper,
            } => Some((*dest, *input, *helper)),
            _ => None,
        })
        .collect();
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].2, plan.helper_index());
    assert_eq!(plan.helper_name(), "uppercase_ascii");
    let proof = verify_pure_byte_io(&plan).unwrap();
    assert_eq!(proof.plan(), &plan);
    assert_eq!(proof.normal_paths(), 514);
    for input in u8::MIN..=u8::MAX {
        for success in [true, false] {
            let byte = input.to_ascii_uppercase();
            let ob = ProofNormalObservation {
                read: Some(ProofReadOutcome::Byte(input)),
                write: Some(ProofWriteObservation { byte, success }),
                return_value: ProofValue::U8(if success { 0 } else { 3 }),
            };
            assert!(proof.observations().contains(&ob));
        }
    }
    for (input, code) in [(ProofReadOutcome::Eof, 1), (ProofReadOutcome::Error, 2)] {
        assert!(proof.observations().contains(&ProofNormalObservation {
            read: Some(input),
            write: None,
            return_value: ProofValue::U8(code),
        }));
    }
}

#[test]
fn same_name_different_exact_graph_changes_observation() {
    let identity = "#[verified] #[total] fn uppercase_ascii(value:u8)->u8 ensures{result==value}{return value;}";
    let source = format!(
        "{identity}\n#[verified]{}",
        SOURCE.split("#[verified]").last().unwrap()
    );
    let proof = verify_pure_byte_io(&lower(&source)).unwrap();
    assert!(proof.observations().contains(&ProofNormalObservation {
        read: Some(ProofReadOutcome::Byte(97)),
        write: Some(ProofWriteObservation {
            byte: 97,
            success: true
        }),
        return_value: ProofValue::U8(0),
    }));
}

#[test]
fn ordinary_wrong_contract_and_weak_image_fail_closed() {
    let wrong = SOURCE.replace("return value - 32;", "return value;");
    assert!(
        matches!(verify_pure_byte_io(&lower(&wrong)), Err(PureByteIoError::Ordinary(findings)) if findings.iter().any(|f| f.verdict == Verdict::Refuted))
    );
    let weak = "#[verified] #[total] fn uppercase_ascii(value:u8)->u8 ensures{true}{return value;}";
    let source = format!(
        "{weak}\n#[verified]{}",
        SOURCE.split("#[verified]").last().unwrap()
    );
    assert!(matches!(
        verify_pure_byte_io(&lower(&source)),
        Err(PureByteIoError::Image(
            FiniteByteImageError::ProofInconclusive(_)
        ))
    ));
}

#[test]
fn incorrect_effect_source_keeps_real_path_counterexample() {
    let wrong = SOURCE.replace("if written { return 0; }", "if written { return 3; }");
    assert!(matches!(
        verify_pure_byte_io(&lower(&wrong)),
        Err(PureByteIoError::Path {
            input: ProofReadOutcome::Byte(0),
            write_success: true,
            error: PureByteIoPathError::WrongReturn {
                expected: 0,
                observed: 3
            }
        })
    ));
    let wrong = SOURCE.replace("status == 0", "status == 1");
    assert!(matches!(
        verify_pure_byte_io(&lower(&wrong)),
        Err(PureByteIoError::Path { .. })
    ));
    // All data cases still work, but the first nondata schedule would
    // invoke the helper; this must not be hidden by the return set.
    let wrong = SOURCE.replace("status == 0", "true");
    assert!(matches!(
        verify_pure_byte_io(&lower(&wrong)),
        Err(PureByteIoError::Path {
            input: ProofReadOutcome::Eof,
            error: PureByteIoPathError::CallNotOnCurrentInput,
            ..
        })
    ));
    let wrong = SOURCE
        .replace("let output:u8 = uppercase_ascii(byte);", "")
        .replace(
            "let status:u8 = io_read_byte",
            "let output:u8 = uppercase_ascii(byte);\n    let status:u8 = io_read_byte",
        );
    assert!(matches!(
        verify_pure_byte_io(&lower(&wrong)),
        Err(PureByteIoError::Path {
            error: PureByteIoPathError::CallNotOnCurrentInput,
            ..
        })
    ));
    let wrong = SOURCE.replace("let output:u8", "byte = 0;\n        let output:u8");
    assert!(matches!(
        verify_pure_byte_io(&lower(&wrong)),
        Err(PureByteIoError::Path {
            input: ProofReadOutcome::Byte(1),
            error: PureByteIoPathError::CallNotOnCurrentInput,
            ..
        })
    ));
    let wrong = SOURCE.replace(" || result == 3", "");
    assert!(matches!(
        verify_pure_byte_io(&lower(&wrong)),
        Err(PureByteIoError::Path {
            write_success: false,
            error: PureByteIoPathError::SourceReturnContract { observed: 3 },
            ..
        })
    ));
}

#[test]
fn unsupported_shape_and_other_effects_never_lower() {
    for source in [
        SOURCE.replace("uppercase_ascii(byte);", "uppercase_ascii(97);"),
        SOURCE.replace("io_write_byte(output)", "io_write_byte(byte)"),
        SOURCE.replace("let output:u8", "let mut output:u8"),
        SOURCE.replace(
            "let output:u8",
            "let duplicate:u8=uppercase_ascii(byte);\n        let output:u8",
        ),
        SOURCE.replace("effects [Io]", "effects [Alloc, Io]"),
        SOURCE.replace(
            "fn uppercase_ascii(value:u8)",
            "fn uppercase_ascii(value:u64)",
        ),
        SOURCE.replace("#[total]", ""),
        SOURCE.replace(
            "ensures { value < 97",
            "requires { value < 255 }\n    ensures { value < 97",
        ),
        SOURCE
            .replace("let output:u8", "let other:u8=byte;\n        let output:u8")
            .replace("uppercase_ascii(byte);", "uppercase_ascii(other);"),
    ] {
        let lowered = rable_syntax::parse(&source).and_then(|ast| lower_source(&ast));
        assert!(lowered.is_err(), "unexpectedly lowered {source}");
    }
}

#[test]
fn independent_reference_executes_the_body_not_a_claimed_image() {
    use rable_semantics::byte_buffer_cfg::ReadOutcome;
    use rable_semantics::pure_byte_io::observe;

    let wrong = SOURCE.replace("return value - 32;", "return value;");
    let plan = lower(&wrong);
    // The actual body violates its contract and the ordinary evaluator
    // traps, rather than substituting the value claimed by that contract.
    assert!(matches!(
        observe(&plan, ReadOutcome::Byte(97), true),
        Err(rable_semantics::pure_byte_io::ReferenceError::Helper {
            input: 97,
            outcome: rable_semantics::Outcome::Trapped(_),
        })
    ));
    assert!(matches!(
        verify_pure_byte_io(&plan),
        Err(PureByteIoError::Ordinary(_))
    ));
}

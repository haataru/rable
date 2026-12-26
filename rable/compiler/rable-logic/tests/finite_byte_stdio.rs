//! Compare two separately lowered and verified source files. A successful
//! ordinary/effect admission on its own does not prove their composition.
use rable_logic::{
    FiniteByteImageError, FiniteByteStdioError, ProofNormalObservation, ProofReadOutcome,
    ProofValue, ProofWriteObservation, VerifiedByteBuffer, VerifiedProgram,
    check_finite_byte_stdio, verify, verify_byte_buffer,
};
use rable_mir::byte_buffer::lower_source;

const PURE: &str = include_str!("../../../library/ascii_case.rb");
const UPPER: &str = include_str!("../../../examples/ascii-byte-observation/main.rb");
const ECHO: &str = include_str!("../../../examples/stdio-byte/main.rb");
const IDENTITY: &str =
    "#[verified] #[total] fn uppercase_ascii(x:u8)->u8 ensures{result==x}{return x;}";

fn pure(source: &str) -> VerifiedProgram {
    let mir = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = verify(&mir);
    report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings))
}

fn effect(source: &str) -> VerifiedByteBuffer {
    let ast = rable_syntax::parse(source).unwrap();
    let (f, allowed) = lower_source(&ast).unwrap();
    verify_byte_buffer(&f, &allowed).unwrap()
}

fn check(pure: &VerifiedProgram, effect: &VerifiedByteBuffer) -> Result<(), FiniteByteStdioError> {
    check_finite_byte_stdio(pure, "uppercase_ascii", effect)
}

#[test]
fn ascii_case_has_exact_success_failure_and_nondata_observations() {
    let (helper, io) = (pure(PURE), effect(UPPER));
    let before_pure = helper.program().clone();
    let before_effect = io.function().clone();
    let before_observations = io.observed_normal_observations().to_vec();
    check(&helper, &io).unwrap();
    assert_eq!(*helper.program(), before_pure);
    assert_eq!(*io.function(), before_effect);
    assert_eq!(io.observed_normal_observations(), before_observations);
    assert_eq!(io.normal_paths(), 514);
    assert_eq!(before_observations.len(), 514);
    for input in u8::MIN..=u8::MAX {
        let byte = input.to_ascii_uppercase();
        for success in [true, false] {
            let obs = ProofNormalObservation {
                read: Some(ProofReadOutcome::Byte(input)),
                write: Some(ProofWriteObservation { byte, success }),
                return_value: ProofValue::U8(if success { 0 } else { 3 }),
            };
            assert!(before_observations.contains(&obs));
            assert_eq!(obs.stdout_byte(), success.then_some(byte));
        }
    }
    for (outcome, code) in [(ProofReadOutcome::Eof, 1), (ProofReadOutcome::Error, 2)] {
        let obs = ProofNormalObservation {
            read: Some(outcome),
            write: None,
            return_value: ProofValue::U8(code),
        };
        assert!(before_observations.contains(&obs));
        assert_eq!(obs.stdout_byte(), None);
    }
}

#[test]
fn ordinary_identity_reuses_exactly_the_same_diagnostic() {
    check(&pure(IDENTITY), &effect(ECHO)).unwrap();
    // Same name, same signature, different actual verified graph.
    assert!(matches!(
        check(&pure(IDENTITY), &effect(UPPER)),
        Err(FiniteByteStdioError::ObservationMismatch { .. })
    ));
}

#[test]
fn one_wrong_byte_is_not_hidden_by_unchanged_return_contract() {
    let helper = pure(PURE);
    let io = effect(&UPPER.replace("if is_z { mapped = 90; }", "if is_z { mapped = 89; }"));
    assert_eq!(io.normal_paths(), 514);
    assert!(matches!(
        check(&helper, &io),
        Err(FiniteByteStdioError::ObservationMismatch {
            missing: Some(ProofNormalObservation {
                read: Some(ProofReadOutcome::Byte(122)),
                write: Some(ProofWriteObservation { byte: 90, .. }),
                ..
            }),
            unexpected: Some(ProofNormalObservation {
                read: Some(ProofReadOutcome::Byte(122)),
                write: Some(ProofWriteObservation { byte: 89, .. }),
                ..
            })
        })
    ));
}

#[test]
fn swapped_write_returns_and_eof_write_are_rejected() {
    let helper = pure(IDENTITY);
    let swap = ECHO
        .replace("if written { return 0; }", "if written { return 255; }")
        .replace("return 3;", "return 0;")
        .replace("return 255;", "return 3;");
    assert_ne!(swap, ECHO);
    let io = effect(&swap);
    assert_eq!(io.normal_paths(), 514);
    assert!(matches!(
        check(&helper, &io),
        Err(FiniteByteStdioError::ObservationMismatch { .. })
    ));
    // This already-admitted program writes on EOF instead of on data.
    let spurious = ECHO.replace("status == 0", "status == 1");
    assert!(matches!(
        check(&helper, &effect(&spurious)),
        Err(FiniteByteStdioError::ObservationMismatch { .. })
    ));
}

#[test]
fn weak_pure_contract_and_incomplete_signature_fail_closed() {
    let weak = pure("#[verified] #[total] fn uppercase_ascii(x:u8)->u8 ensures{true}{return x;}");
    let io = effect(ECHO);
    assert!(matches!(
        check(&weak, &io),
        Err(FiniteByteStdioError::Image(
            FiniteByteImageError::ProofInconclusive(_)
        ))
    ));
    let partial =
        pure("#[verified] #[total] fn uppercase_ascii(x:u8)->u8 requires{x<255}{return x;}");
    assert!(matches!(
        check(&partial, &io),
        Err(FiniteByteStdioError::Image(
            FiniteByteImageError::InvalidSignature
        ))
    ));
}

#[test]
fn writing_before_read_and_extra_effects_are_outside_profile() {
    let helper = pure(IDENTITY);
    let reordered = r#"
        #[verified] fn main()->u8 effects [Io] ensures{result==0||result==1||result==2||result==3}{
            let mut byte:u8=0;
            let written:bool=io_write_byte(byte);
            let status:u8=io_read_byte(&mut byte);
            if written {return status;}
            return 3;
        }
    "#;
    assert!(matches!(
        check(&helper, &effect(reordered)),
        Err(FiniteByteStdioError::WriteBeforeRead)
    ));
    let extra = ECHO.replace("effects [Io]", "effects [Alloc, Io]").replace(
        "let mut byte: u8 = 0;",
        "let mut workspace:Vec<u8> = vec_empty::<u8>();\n    vec_drop(workspace);\n    let mut byte: u8 = 0;",
    );
    assert!(matches!(
        check(&helper, &effect(&extra)),
        Err(FiniteByteStdioError::UnsupportedEffectProfile)
    ));
}

#[test]
fn source_declared_return_contract_is_not_replaced_by_diagnostic() {
    let source = ECHO.replace(" || result == 3", "");
    let (f, allowed) = lower_source(&rable_syntax::parse(&source).unwrap()).unwrap();
    assert!(verify_byte_buffer(&f, &allowed).is_err());
}

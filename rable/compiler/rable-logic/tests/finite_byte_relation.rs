use rable_logic::{
    FiniteByteRelationError, Verdict, VerifiedProgram, check_finite_byte_relation, verify,
};
use rable_mir::lower;

fn admitted(source: &str) -> VerifiedProgram {
    let parsed = rable_syntax::parse(source).expect("fixture parses");
    let program = lower(&parsed).expect("fixture lowers");
    let report = verify(&program);
    report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings))
}

const UPPER: &str = include_str!("../../../library/ascii_case.rb");
const EXACT: &str = r#"
#[verified] #[total]
fn observed(x:u8, y:u8)->bool
    ensures { result == (
        ((x>=97 && x<=122) && y+32==x) ||
        ((x<97 || x>122) && y==x)) }
{
    if x>=97 && x<=122 {return y==x-32;}
    return y==x;
}
"#;

#[test]
fn actual_ordinary_contracts_prove_the_whole_byte_relation_without_changing_program() {
    let original = admitted(&format!("{UPPER}\n{EXACT}"));
    let before = original.program().clone();
    let report = check_finite_byte_relation(&original, "uppercase_ascii", "observed").unwrap();
    assert_eq!(report.verdict, Verdict::Proved, "{:?}", report.findings);
    assert_eq!(report.implementation, "uppercase_ascii");
    assert_eq!(report.observation, "observed");
    assert!(
        report
            .findings
            .iter()
            .any(|finding| finding.function == report.relation_function
                && finding.verdict == Verdict::Proved)
    );
    assert_eq!(&before, original.program());
    assert!(
        !original
            .program()
            .functions
            .iter()
            .any(|f| f.name == report.relation_function)
    );
}

#[test]
fn independently_valid_but_wrong_observation_is_refuted_and_keeps_witness() {
    let original = admitted(&format!(
        "{UPPER}\n{}",
        "#[verified] #[total] fn observed(x:u8,y:u8)->bool ensures{result==(x==y)}{return x==y;}"
    ));
    let report = check_finite_byte_relation(&original, "uppercase_ascii", "observed").unwrap();
    assert_eq!(report.verdict, Verdict::Refuted, "{:?}", report.findings);
    let witness = report
        .findings
        .iter()
        .find(|f| f.function == report.relation_function && f.verdict == Verdict::Refuted)
        .expect("actual composition finding");
    assert!(
        witness
            .counterexample
            .iter()
            .any(|(name, value)| name == "input"
                && value.parse::<u8>().is_ok_and(|v| (97..=122).contains(&v))),
        "{witness:?}"
    );
}

#[test]
fn weak_but_correct_observation_is_not_promoted_to_a_proof() {
    let source = r#"
        #[verified] #[total]
        fn observed(x:u8,y:u8)->bool ensures{true} {
            if x>=97 && x<=122 {return y==x-32;}
            return y==x;
        }
    "#;
    let original = admitted(&format!("{UPPER}\n{source}"));
    let report = check_finite_byte_relation(&original, "uppercase_ascii", "observed").unwrap();
    assert_eq!(report.verdict, Verdict::Unknown, "{:?}", report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.function == report.relation_function && f.verdict == Verdict::Unknown)
    );
}

#[test]
fn invalid_functions_and_preconditions_are_not_a_total_byte_relation() {
    let variants = [
        ("#[verified] #[total] fn bad(x:u16)->u16 {return x;}", true),
        (
            "#[verified] #[total] fn bad(x:u8)->bool {return true;}",
            true,
        ),
        ("#[total] fn bad(x:u8)->u8 {return x;}", true),
        ("#[verified] fn bad(x:u8)->u8 {return x;}", true),
        (
            "#[verified] #[total] fn bad(x:u8)->u8 requires{x<97} {return x;}",
            true,
        ),
        (
            "#[verified] #[total] fn bad(x:u8)->bool {return true;}",
            false,
        ),
        (
            "#[verified] #[total] fn bad(x:u8,y:u16)->bool {return true;}",
            false,
        ),
        (
            "#[verified] #[total] fn bad(x:u8,y:u8)->u8 {return x;}",
            false,
        ),
        (
            "#[verified] #[total] fn bad(x:u8,y:u8)->bool requires{x<97} {return true;}",
            false,
        ),
    ];
    for (bad, implementation) in variants {
        let p = admitted(&format!("{UPPER}\n{EXACT}\n{bad}"));
        let error = if implementation {
            check_finite_byte_relation(&p, "bad", "observed").unwrap_err()
        } else {
            check_finite_byte_relation(&p, "uppercase_ascii", "bad").unwrap_err()
        };
        let expected = if implementation {
            FiniteByteRelationError::InvalidImplementation { name: "bad".into() }
        } else {
            FiniteByteRelationError::InvalidObservation { name: "bad".into() }
        };
        assert_eq!(error, expected, "{bad}");
    }
    let p = admitted(&format!("{UPPER}\n{EXACT}"));
    assert_eq!(
        check_finite_byte_relation(&p, "absent", "observed").unwrap_err(),
        FiniteByteRelationError::MissingFunction {
            name: "absent".into()
        }
    );
}

#[test]
fn reserved_wrapper_name_collision_never_overwrites_a_function() {
    let p = admitted(&format!(
        "{UPPER}\n{EXACT}\n{}",
        "fn __rable_finite_byte_relation()->u8{return 7;}"
    ));
    assert_eq!(
        check_finite_byte_relation(&p, "uppercase_ascii", "observed").unwrap_err(),
        FiniteByteRelationError::RelationNameCollision
    );
}

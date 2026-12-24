use rable_logic::{Verdict, certify_linear, verify};
use rable_mir::{Program, freestanding_entry, lower};

fn mir(source: &str) -> Program {
    lower(&rable_syntax::parse(source).expect("parse fixture")).expect("lower fixture")
}

const CLOSED: &str = "
    #[verified]
    #[total]
    fn boot_main() -> i64 ensures { result == 42 } {
        return twice(21);
    }
    #[verified]
    #[total]
    fn twice(x: i64) -> i64
        requires { 0 <= x && x < 100 }
        ensures { result == x + x }
    {
        return x + x;
    }
";

#[test]
fn no_main_closed_function_and_helper_have_whole_module_proofs() {
    let program = mir(CLOSED);
    assert!(!program.functions.iter().any(|f| f.name == "main"));
    let report = verify(&program);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    assert_eq!(admitted.program(), &program);
    let boot = program
        .functions
        .iter()
        .find(|f| f.name == "boot_main")
        .unwrap();
    assert!(boot.verified && boot.total && boot.params.is_empty());
    assert!(boot.requires.is_empty());
    let certified = certify_linear(&program).expect("independent linear contradiction proofs");
    assert_eq!(certified.verified().program(), &program);
    assert!(!certified.certificates().is_empty());
}

#[test]
fn unproved_closed_entry_does_not_get_a_token() {
    let program = mir("#[verified] #[total] fn boot_main()->i64
         ensures{result==42}{return 41;}");
    let report = verify(&program);
    assert!(report.verified.is_none());
    assert!(report.findings.iter().any(|f| f.function == "boot_main"
        && f.verdict == Verdict::Refuted
        && f.counterexample.is_empty()));
    assert!(certify_linear(&program).is_err());
}

#[test]
fn unrelated_unproved_function_still_blocks_whole_module() {
    // Freestanding export selects one entry and its reachable code, but
    // ordinary proof admission must still validate every function.
    let mut source = CLOSED.to_owned();
    source.push_str(" fn unused()->i64 ensures{false}{return 0;}");
    let program = mir(&source);
    let report = verify(&program);
    assert!(report.verified.is_none());
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.function == "unused" && f.verdict == Verdict::Refuted)
    );
    assert!(certify_linear(&program).is_err());
}

#[test]
fn external_entry_policy_is_stricter_than_ordinary_admission() {
    for source in [
        // The ordinary proof is conditional on typed argument and precondition.
        "#[verified] #[total] fn boot_main(x:u8)->u8 requires{x<255} ensures{result>x}{return x+1;}",
        // Closed mathematical tautology, but not a literal true precondition.
        "#[verified] #[total] fn boot_main()->i64 requires{1==1} ensures{result==0}{return 0;}",
        // These functions are supported by the ordinary proof path, but must
        // explicitly promise verified total behavior at the external boundary.
        "#[total] fn boot_main()->i64 {return 0;}",
        "#[verified] fn boot_main()->i64 {return 0;}",
        // Aggregate result is legal on an internal total helper, not the
        // externally visible scalar System V entry.
        "#[verified] #[total] fn boot_main()->[i8;1]{return [1];}",
    ] {
        let program = mir(source);
        let report = verify(&program);
        assert!(report.verified.is_some(), "{source}\n{:?}", report.findings);
        assert!(
            freestanding_entry(&program, "boot_main").is_err(),
            "{source}"
        );
    }
    let program = mir(CLOSED);
    assert!(freestanding_entry(&program, "missing").is_err());
}

#[test]
fn target_can_select_closed_verified_entry_from_exact_admitted_program() {
    let program = mir(CLOSED);
    let admitted = verify(&program).verified.expect("ordinary proof token");
    let entry = freestanding_entry(admitted.program(), "boot_main")
        .expect("closed verified total function is eligible for export");
    assert_eq!(entry.name, "boot_main");
    // Literal true is allowed at the closed external boundary.
    let program = mir(
        "#[verified] #[total] fn boot_main()->i64 requires{true} ensures{result==1}{return 1;}",
    );
    let certified = certify_linear(&program).expect("independent linear proof token");
    assert!(freestanding_entry(certified.verified().program(), "boot_main").is_ok());
}

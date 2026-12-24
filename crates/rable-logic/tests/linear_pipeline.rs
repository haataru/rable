//! The compiler's exact ordinary UNSAT scripts, not reconstructed formulas.
use rable_logic::{
    QueryOutcome, certify_linear, linear::check_query_certificate, verify_with_trace,
};

fn program(source: &str) -> rable_mir::Program {
    rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap()
}

#[test]
fn exact_actual_query_certification_with_two_parameters() {
    let p = program(
        r#"
#[verified] #[total]
fn add_small(x:i16, y:i16)->i16
    requires { x >= 0 && x <= 100 }
    requires { y >= 0 && y <= 100 }
    ensures { result >= 0 && result <= 200 }
    ensures { result == old(x)+old(y) }
{ return x + y; }
#[verified] #[total]
fn main()->i16 ensures { result == 30 } { return add_small(10,20); }
"#,
    );
    let (ordinary, trace) = verify_with_trace(&p);
    assert!(ordinary.verified.is_some());
    let c = certify_linear(&p).unwrap();
    assert_eq!(c.verified().program(), &p);
    assert_eq!(c.total_queries(), trace.len());
    let unsat: Vec<_> = trace
        .iter()
        .filter(|q| q.outcome == QueryOutcome::Unsat)
        .collect();
    assert!(!unsat.is_empty());
    assert_eq!(c.certificates().len(), unsat.len());
    for (proof, query) in c.certificates().iter().zip(unsat) {
        assert_eq!(proof.query_id, query.id);
        assert_eq!(proof.query, query.smtlib);
        check_query_certificate(&proof.query, &proof.certificate).unwrap();
    }
}

#[test]
fn nonlinear_sat_solver_success_is_not_linear_admission() {
    let p = program(
        r#"
#[verified] #[total]
fn square(x:i16)->i16 requires { x >= 0 && x <= 10 }
    ensures { result == old(x) * old(x) }
{ return x*x; }
"#,
    );
    assert!(verify_with_trace(&p).0.verified.is_some());
    assert!(certify_linear(&p).is_err());
}

#[test]
fn false_contract_does_not_get_a_certified_capability() {
    let p = program("#[verified] #[total] fn main()->i64 ensures {result==7} {return 8;}");
    assert!(certify_linear(&p).is_err());
}

#[test]
fn contradiction_in_second_parameter_does_not_validate_vacuous_contract() {
    let p = program(
        "#[verified] #[total] fn f(x:i8,y:i8)->i8 requires {x>0} requires {y>0} requires {y<0} {return x;}",
    );
    assert!(certify_linear(&p).is_err());
}

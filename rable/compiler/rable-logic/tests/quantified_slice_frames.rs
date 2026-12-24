use rable_logic::{Verdict, verify};
use rable_mir::lower;

#[test]
fn page_preparation_composes_quantified_fill_and_frame_contracts() {
    let source = include_str!("../../../examples/exclusive-slices/page_buffer/page.rb");
    let program =
        lower(&rable_syntax::parse(source).expect("parse fixture")).expect("lower fixture");
    let report = verify(&program);
    assert!(report.verified.is_some(), "{:?}", report.findings);
}
#[test]
fn false_quantified_slice_frame_is_not_admitted() {
    let source = "#[total] fn bad(r:&mut [i64]) requires{(*r).len()==2 && (*r)[0]==7 && (*r)[1]==9} ensures{forall k:u64 in 1..(*r).len(){(*r)[k]==old(*r)[k]}}{(*r)[1]=8;}";
    let program =
        lower(&rable_syntax::parse(source).expect("parse fixture")).expect("lower fixture");
    let report = verify(&program);
    assert!(report.verified.is_none());
    let witness = report
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    assert_eq!(
        witness.counterexample,
        [
            ("r.len".into(), "2".into()),
            ("r[0]".into(), "7".into()),
            ("r[1]".into(), "9".into())
        ]
    );
}

fn checked(src: &str) -> rable_mir::Program {
    let p = lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture");
    let r = verify(&p);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
    p
}

#[test]
fn finite_quantifier_preserves_short_circuit_for_both_polarities() {
    use rable_semantics::{Outcome, Value, execute};
    for (quantified, expected) in [
        ("exists k:u64 in 0..(*r).len(){(*r)[k+1]==9}", true),
        ("forall k:u64 in 0..(*r).len(){(*r)[k+1]==8}", false),
    ] {
        let p = checked(&format!(
            "#[total] fn f(r:&[i64])->bool requires{{(*r).len()==2 && (*r)[1]==9}} ensures{{result==({quantified})}}{{return {expected};}}"
        ));
        // k=0 decides the quantified predicate. k=1 would access beyond
        // the logical length, but is never evaluated by the interpreter.
        assert_eq!(
            execute(
                &p,
                "f",
                &[Value::SharedSlice(vec![Value::I64(0), Value::I64(9)])],
                100_000
            ),
            Outcome::Returned(Value::Bool(expected))
        );
    }
}

#[test]
fn finite_quantifier_requires_definedness_at_actually_reached_bad_element() {
    for predicate in [
        "exists k:u64 in 0..(*r).len(){(*r)[k+1]==8}",
        "forall k:u64 in 0..(*r).len(){(*r)[k+1]==9}",
    ] {
        let source = format!(
            "#[total] fn f(r:&[i64])->bool requires{{(*r).len()==2 && (*r)[0]==7 && (*r)[1]==9}} ensures{{result==({predicate})}}{{return true;}}"
        );
        let p = lower(&rable_syntax::parse(&source).unwrap()).unwrap();
        let r = verify(&p);
        assert!(r.verified.is_none());
        let witness = r
            .findings
            .iter()
            .find(|f| f.verdict == Verdict::Refuted)
            .unwrap_or_else(|| panic!("{:?}", r.findings));
        assert!(witness.obligation.contains("definedness"));
        assert_eq!(
            witness.counterexample,
            [
                ("r.len".into(), "2".into()),
                ("r[0]".into(), "7".into()),
                ("r[1]".into(), "9".into())
            ]
        );
    }
}

#[test]
fn finite_quantifier_empty_and_above_capacity_lower_limit_are_exact() {
    use rable_semantics::{Outcome, Value, execute};
    let p = checked(
        "#[total] fn f(r:&[i64])->bool requires{(*r).len()==0} ensures{(forall k:u64 in 0..(*r).len(){(*r)[k]==0}) && !(exists k:u64 in 0..(*r).len(){(*r)[k]==0}) && (forall k:u64 in 65..(*r).len(){(*r)[k]==0}) && !(exists k:u64 in 18446744073709551615..(*r).len(){(*r)[k]==0})}{return true;}",
    );
    assert_eq!(
        execute(&p, "f", &[Value::SharedSlice(vec![])], 100_000),
        Outcome::Returned(Value::Bool(true))
    );
    let p = checked(
        "#[total] fn f(r:&[i64])->bool ensures{(forall k:u64 in 64..(*r).len(){(*r)[k]==0}) && !(exists k:u64 in 64..(*r).len(){(*r)[k]==0})}{return true;}",
    );
    assert_eq!(
        execute(
            &p,
            "f",
            &[Value::SharedSlice(vec![Value::I64(1); 64])],
            100_000
        ),
        Outcome::Returned(Value::Bool(true))
    );
}

#[test]
fn finite_quantifier_includes_last_cell_and_nonzero_start() {
    use rable_semantics::{Outcome, Value, execute};
    let p = checked(
        "#[total] fn f(r:&[i64])->bool requires{(*r).len()==64 && (*r)[63]==9} ensures{result==(exists k:u64 in 63..(*r).len(){(*r)[k]==9})}{return true;}",
    );
    let mut cells = vec![Value::I64(0); 64];
    cells[63] = Value::I64(9);
    assert_eq!(
        execute(&p, "f", &[Value::SharedSlice(cells)], 100_000),
        Outcome::Returned(Value::Bool(true))
    );
}

#[test]
fn full_capacity_and_empty_endpoint_use_exact_symbolic_fallback_if_needed() {
    let source = include_str!("../../../examples/exclusive-slices/boundary_extent.rb");
    let p = lower(&rable_syntax::parse(source).expect("parse fixture")).expect("lower fixture");
    let (report, trace) = rable_logic::verify_with_trace(&p);
    assert!(report.verified.is_some(), "{:?}", report.findings);
    // Literal captured length 64 and len-1=63 make the caller's
    // full frame quantifier-free without discarding the frame.
    assert!(
        trace
            .iter()
            .filter(|q| q.function == "main")
            .all(|q| !q.smtlib.contains("(forall")),
        "expected literal extent expansion in caller"
    );
}

#[test]
fn overlarge_finite_formula_falls_back_to_original_symbolic_quantifier() {
    use rable_semantics::{Outcome, Value, execute};
    // Compact original quantified formula, but each literal-substituted
    // k*1 forces a symbolic selection chain of 64 cells on both sides.
    // The resulting finite expansion exceeds the local size budget.
    let p=lower(&rable_syntax::parse("#[total] fn f(r:&[i64])->bool ensures{forall k:u64 in 0..(*r).len(){(*r)[k*1]==(*r)[k*1]}}{return true;}").unwrap()).unwrap();
    let (r, trace) = rable_logic::verify_with_trace(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert!(
        trace
            .iter()
            .any(|q| q.function == "f" && q.smtlib.contains("(forall")),
        "expected actual fallback query"
    );
    assert_eq!(
        execute(
            &p,
            "f",
            &[Value::SharedSlice(vec![Value::I64(7); 64])],
            100_000
        ),
        Outcome::Returned(Value::Bool(true))
    );
}

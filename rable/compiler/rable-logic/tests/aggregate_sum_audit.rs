//! Independent regressions for phase32's representation/proof boundary.
use rable_logic::portable::QueryEvidence;
use rable_logic::{Verdict, check_portable, generate_portable, verify};
use rable_mir::{Expr, ExprKind, Program, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).unwrap()).unwrap()
}
#[test]
fn portable_sat_witness_cannot_change_any_inactive_nested_payload_leaf() {
    let p = mir(
        "struct S{x:i8,b:bool} enum R{A([S;2]),B([u16;1]),Z([S;0])} fn f(r:R)->u64 requires{is_variant(r,R::Z)} ensures{result==0}{return payload(r,R::Z,0).len();}",
    );
    let proof = generate_portable(&p).expect("zero-payload exact linear proof");
    assert!(check_portable(&p, &proof).is_ok());
    let qi=proof.queries.iter().position(|q| matches!(&q.evidence, QueryEvidence::Sat(values) if values.iter().any(|(n,v)|n=="v0"&&v=="2"))).expect("actual nonvacuity SAT witness for Z");
    for (name, value) in [
        ("v1", "1"),
        ("v2", "true"),
        ("v3", "-1"),
        ("v4", "true"),
        ("v5", "1"),
    ] {
        let mut bad = proof.clone();
        let QueryEvidence::Sat(values) = &mut bad.queries[qi].evidence else {
            unreachable!()
        };
        let slot = values
            .iter_mut()
            .find(|(n, _)| n == name)
            .expect("full typed inactive leaf witness");
        assert_ne!(slot.1, value);
        slot.1 = value.into();
        assert!(check_portable(&p, &bad).is_err(), "inactive leaf {name}");
    }
}
#[test]
fn concrete_zero_payload_witness_does_not_invent_storage_or_inactive_fields() {
    let p = mir(
        "struct S{x:i64} enum R{Z([S;0]),V(S)} fn bad(r:R)->u64 requires{is_variant(r,R::Z)} ensures{result==1}{return payload(r,R::Z,0).len();}",
    );
    let report = verify(&p);
    assert!(report.verified.is_none());
    let finding = report
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .expect("concrete failure");
    assert_eq!(finding.counterexample, [("r".into(), "Z".into())]);
}
#[test]
fn inactive_zero_width_payload_keeps_nominal_type_and_correct_projection() {
    let mut p = mir(
        "struct A{x:i64} struct B{x:i64} enum R{A([A;0]),B([B;0])} fn f(r:R)->u64 requires{is_variant(r,R::A)}{return payload(r,R::A,0).len();}",
    );
    assert!(verify(&p).verified.is_some());
    // Build an exact source-level precondition with a mismatched (but still
    // zero-word) payload annotation. The scanner must reject the nominal
    // substitution, not infer type compatibility from identical ABI width.
    let f = &mut p.functions[0];
    let arg = f.params[0];
    let sum = f.locals[arg].ty.clone();
    let Ty::Sum { variants, .. } = &sum else {
        unreachable!()
    };
    let forged = variants[1].1[0].clone();
    f.ensures.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(
            rable_mir::BinOp::Eq,
            Box::new(Expr {
                ty: Ty::U64,
                kind: ExprKind::Len(Box::new(Expr {
                    ty: forged,
                    kind: ExprKind::SumField {
                        base: Box::new(Expr {
                            ty: sum,
                            kind: ExprKind::Local(arg),
                        }),
                        variant: 0,
                        field: 0,
                    },
                })),
            }),
            Box::new(Expr {
                ty: Ty::U64,
                kind: ExprKind::Int(0),
            }),
        ),
    });
    assert!(verify(&p).verified.is_none());
}
#[test]
fn wrong_return_tag_contract_not_admitted_as_canonical_default() {
    let p = mir(
        "struct S{x:i64} enum R{A(S),B([S;0])} #[total] fn bad(s:S)->R ensures{is_variant(result,R::B)}{return R::A(s);}",
    );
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

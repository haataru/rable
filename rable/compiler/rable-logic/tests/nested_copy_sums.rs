//! Logic-specific tests of the direct nested Copy sum representation and
//! counterexample replay. These do not broaden aggregate source equality.
use rable_logic::portable::QueryEvidence;
use rable_logic::{Verdict, check_portable, generate_portable, verify, verify_with_trace};
use rable_mir::{BinOp, Expr, ExprKind, Local, Program, Ty, lower};

const TYPES: &str =
    "enum Option<T>{None,Some(T)} enum Result<T,E>{Ok(T),Err(E)} struct Rec{x:i8,b:bool}";
const NAMED: &str = "enum Inner{Zero(u16),Data(i8,bool)} enum Outer{Ok(Inner),Err(u8)}";

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse nested sum fixture"))
        .expect("lower nested sum fixture")
}

fn verified(src: &str) -> Program {
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
    p
}

#[test]
fn nested_generic_record_scalar_and_array_payloads_through_calls_and_guards() {
    verified(&format!(
        "{TYPES}
        #[total] fn make(x:i64)->Result<Option<i64>,u8>
            ensures{{is_variant(result,Result::<Option<i64>,u8>::Ok) &&
                is_variant(payload(result,Result::<Option<i64>,u8>::Ok,0),Option::<i64>::Some) &&
                payload(payload(result,Result::<Option<i64>,u8>::Ok,0),Option::<i64>::Some,0)==x}}
        {{return Result::<Option<i64>,u8>::Ok(Option::<i64>::Some(x));}}
        fn f(x:i64)->i64 ensures{{result==x}}
        {{let r=make(x); return payload(payload(r,Result::<Option<i64>,u8>::Ok,0),Option::<i64>::Some,0);}}
        fn rec(r:Result<Option<Rec>,u8>)->i8
            requires{{is_variant(r,Result::<Option<Rec>,u8>::Ok) &&
                is_variant(payload(r,Result::<Option<Rec>,u8>::Ok,0),Option::<Rec>::Some)}}
            ensures{{result==payload(payload(old(r),Result::<Option<Rec>,u8>::Ok,0),Option::<Rec>::Some,0).x}}
        {{return payload(payload(r,Result::<Option<Rec>,u8>::Ok,0),Option::<Rec>::Some,0).x;}}
        fn arr(r:Result<Option<[u8;2]>,u8>,i:u64)->u8
            requires{{i<2 && is_variant(r,Result::<Option<[u8;2]>,u8>::Ok) &&
                is_variant(payload(r,Result::<Option<[u8;2]>,u8>::Ok,0),Option::<[u8;2]>::Some)}}
            ensures{{result==payload(payload(old(r),Result::<Option<[u8;2]>,u8>::Ok,0),Option::<[u8;2]>::Some,0)[i]}}
        {{return payload(payload(r,Result::<Option<[u8;2]>,u8>::Ok,0),Option::<[u8;2]>::Some,0)[i];}}"
    ));
}

#[test]
fn inner_and_outer_payload_guards_remain_separate() {
    for (requires, expected) in [
        (
            "is_variant(r,Outer::Err)",
            vec![("r".to_owned(), "Err".to_owned())],
        ),
        (
            "is_variant(r,Outer::Ok) && is_variant(payload(r,Outer::Ok,0),Inner::Zero)",
            vec![
                ("r".to_owned(), "Ok".to_owned()),
                ("r.Ok.0".to_owned(), "Zero".to_owned()),
            ],
        ),
    ] {
        let p = mir(&format!(
            "{NAMED} fn fail(r:Outer)->i8 requires{{{requires}}}
            {{return payload(payload(r,Outer::Ok,0),Inner::Data,0);}}"
        ));
        let r = verify(&p);
        assert!(r.verified.is_none());
        let finding = r
            .findings
            .iter()
            .find(|f| f.verdict == Verdict::Refuted)
            .expect("guard failure must replay");
        assert!(finding.obligation.contains("definedness"), "{finding:?}");
        assert_eq!(
            &finding.counterexample[..expected.len()],
            expected.as_slice()
        );
        if requires.contains("Outer::Err") {
            assert!(
                finding
                    .counterexample
                    .iter()
                    .all(|(label, _)| !label.contains(".Ok."))
            );
        } else {
            assert!(
                finding
                    .counterexample
                    .iter()
                    .all(|(label, _)| !label.contains(".Data."))
            );
        }
    }
}

#[test]
fn active_nested_counterexample_displays_only_both_active_paths() {
    let p = mir(&format!(
        "{NAMED} fn bad(r:Outer)->i8
        requires{{is_variant(r,Outer::Ok) && is_variant(payload(r,Outer::Ok,0),Inner::Data) &&
            payload(payload(r,Outer::Ok,0),Inner::Data,0)==(-3) &&
            payload(payload(r,Outer::Ok,0),Inner::Data,1)}}
        ensures{{result==9}}{{return payload(payload(r,Outer::Ok,0),Inner::Data,0);}}"
    ));
    let r = verify(&p);
    assert!(r.verified.is_none());
    let finding = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .expect("concrete nested witness");
    assert_eq!(
        finding.counterexample,
        [
            ("r".into(), "Ok".into()),
            ("r.Ok.0".into(), "Data".into()),
            ("r.Ok.0.Data.0".into(), "-3".into()),
            ("r.Ok.0.Data.1".into(), "true".into()),
        ]
    );
}

#[test]
fn outer_guard_zeros_inner_tag_and_every_descendant_in_query_and_portable_witness() {
    let p = mir(&format!(
        "{NAMED} fn f(r:Outer)->u8 requires{{is_variant(r,Outer::Err)}}
        ensures{{result==0}}{{return 0;}}"
    ));
    let (r, trace) = verify_with_trace(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    for clause in [
        "(or (= v0 0) (= v1 0))",
        "(or (= v0 0) (= v2 0))",
        "(or (= v0 0) (= v3 0))",
        "(or (= v0 0) (= v4 false))",
    ] {
        assert!(trace.iter().any(|q| q.smtlib.contains(clause)), "{clause}");
    }
    // The full trace above checks the conjunction over every descendant.
    // Exercise portable replay independently for each leaf shape, rather than
    // multiplying unrelated disjunctions past the linear certificate's fixed
    // DNF budget. In every case the outer Err guard leaves the inner sum
    // inactive, even when its tag-zero variant itself has an active payload.
    for (types, mutations) in [
        (
            "enum Inner{Zero(u16),Data} enum Outer{Ok(Inner),Err(u8)}",
            vec![
                ("v1", "1"),   // valid, but not zero inner tag while outer inactive
                ("v1", "2"),   // invalid inner tag
                ("v2", "1"),   // tag-zero variant's active slot must also be zero
                ("v3", "256"), // active outer u8 out of range
            ],
        ),
        (
            "enum Inner{Zero,Data(i8)} enum Outer{Ok(Inner),Err}",
            vec![("v2", "-1")], // inactive signed inner slot
        ),
        (
            "enum Inner{Zero,Data(bool)} enum Outer{Ok(Inner),Err}",
            vec![("v2", "true")], // inactive bool inner slot
        ),
    ] {
        let small = mir(&format!(
            "{types} fn f(r:Outer)->u8 requires{{is_variant(r,Outer::Err)}}
            ensures{{result==0}}{{return 0;}}"
        ));
        let proof = generate_portable(&small).expect("nested sum exact portable script");
        assert!(check_portable(&small, &proof).is_ok(), "{types}");
        let qi = proof.queries.iter().position(|q| {
            matches!(&q.evidence, QueryEvidence::Sat(values) if values.iter().any(|(n,v)|n=="v0"&&v=="1"))
        }).expect("complete nonvacuum outer Err witness");
        for (name, val) in mutations {
            let mut bad = proof.clone();
            let QueryEvidence::Sat(values) = &mut bad.queries[qi].evidence else {
                unreachable!()
            };
            let row = values
                .iter_mut()
                .find(|(n, _)| n == name)
                .expect("complete typed witness");
            assert_ne!(row.1, val);
            row.1 = val.into();
            assert!(
                check_portable(&small, &bad).is_err(),
                "{types}: {name}={val}"
            );
        }
    }
}

#[test]
fn nested_aggregate_equality_and_conflicting_nominal_child_are_still_rejected() {
    let mut p = verified(&format!(
        "{NAMED} fn f(r:Outer)->u8 ensures{{result==0}}{{return 0;}}"
    ));
    let param = p.functions[0].params[0];
    let ty = p.functions[0].locals[param].ty.clone();
    let local = Expr {
        ty: ty.clone(),
        kind: ExprKind::Local(param),
    };
    p.functions[0].ensures.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(BinOp::Eq, Box::new(local.clone()), Box::new(local)),
    });
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("aggregate sum equality"))
    );

    let mut p = verified(&format!(
        "{NAMED} fn f(r:Outer)->u8 ensures{{result==0}}{{return 0;}}"
    ));
    let Ty::Sum { variants, .. } = &ty else {
        unreachable!()
    };
    let mut child = variants[0].1[0].clone();
    let Ty::Sum { variants, .. } = &mut child else {
        unreachable!()
    };
    variants[0].1[0] = Ty::I16; // same word width, distinct exact nominal tree
    p.functions[0].locals.push(Local {
        name: "dead_alias".into(),
        ty: child,
        mutable: false,
    });
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("conflicting layouts"))
    );
}

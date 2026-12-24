use rable_logic::{Verdict, certify_linear, verify, verify_with_trace};
use rable_mir::{BinOp, Expr, ExprKind, Local, Program, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn good(src: &str) -> Program {
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
    p
}
const DEFS: &str = "struct Slot{generation:u16,used:bool,data:[u8;2]} struct Table{slots:[Slot;2],tag:bool} enum Response{Empty,Value(Table),Batch([Slot;2]),Zero([u64;0])}";
#[test]
fn exact_contract_and_match_of_deep_owned_record_payload() {
    good(&format!(
        "{DEFS} #[total] fn pack(x:Table)->Response ensures{{is_variant(result,Response::Value)&&payload(result,Response::Value,0).slots[1].data[0]==old(x).slots[1].data[0]}}{{return Response::Value(x);}} fn f(t:Table)->u8 ensures{{result==t.slots[1].data[0]}}{{let mut s=t;let r=pack(s);s.slots[1]=new Slot{{generation:0,used:false,data:[0,0]}};match r{{Response::Empty=>{{return 0;}},Response::Value(copy)=>{{return copy.slots[1].data[0];}},Response::Batch(cells)=>{{return cells[0].data[0];}},Response::Zero(x)=>{{return 0;}},}}}}"
    ));
}
#[test]
fn record_array_payload_selection_and_zero_extent() {
    good(&format!(
        "{DEFS} #[total] fn read(r:Response,i:u64)->u8 requires{{is_variant(r,Response::Batch)&&i<2}} ensures{{result==payload(old(r),Response::Batch,0)[i].data[1]}}{{let mut a=payload(r,Response::Batch,0);let v=a[i];a[i]=new Slot{{generation:0,used:false,data:[0,0]}};return v.data[1];}} fn empty()->u64 ensures{{result==0}}{{return payload(Response::Zero([]),Response::Zero,0).len();}}"
    ));
}
#[test]
fn static_zero_width_payload_and_nested_fields_count_exact_abi() {
    good(
        "struct S{x:i64} enum R{V([S;0]),W([i64;31])} #[total] fn f(r:R)->u64 requires{is_variant(r,R::V)} ensures{result==0}{return payload(r,R::V,0).len();}",
    );
    good(
        "enum R{V([i64;30])} #[total] fn copy(r:R)->R ensures{is_variant(result,R::V)} ensures{payload(result,R::V,0)[29]==payload(old(r),R::V,0)[29]}{return r;}",
    );
}
#[test]
fn fresh_aggregate_inactive_constraints_are_recursive_and_exact() {
    let p = good(
        "struct S{x:u8,b:bool} enum R{A([S;2]),B([u16;1]),Z([S;0])} fn f(r:R)->bool{return is_variant(r,R::Z);}",
    );
    let (_, trace) = verify_with_trace(&p);
    // tag v0; slots A[0].x/b, A[1].x/b, B[0]; Z is logical but zero words.
    let query = &trace[0].smtlib;
    for exact in [
        "(or (= v0 0) (= v1 0))",
        "(or (= v0 0) (= v2 false))",
        "(or (= v0 0) (= v3 0))",
        "(or (= v0 0) (= v4 false))",
        "(or (= v0 1) (= v5 0))",
    ] {
        assert!(query.contains(exact), "missing {exact}\n{query}");
    }
    assert!(!query.contains("declare-const v6"));
}
#[test]
fn linear_profile_proves_scalar_reads_from_aggregate_payload() {
    let p = good(
        "struct S{x:i64,flag:bool} enum R{Ok(S),Err([u8;0])} #[total] fn get(r:R)->i64 requires{is_variant(r,R::Ok)} ensures{result==payload(old(r),R::Ok,0).x}{return payload(r,R::Ok,0).x;}",
    );
    certify_linear(&p).expect("exact linear tag and field proof");
}
#[test]
fn weak_sum_contract_cannot_invent_tag_or_payload() {
    let p = mir(
        "struct S{x:i64} enum R{Ok(S),Err} #[total] fn pack(s:S)->R ensures{is_variant(result,R::Ok)}{return R::Ok(s);} fn bad(s:S)->i64 ensures{result==s.x}{return payload(pack(s),R::Ok,0).x;}",
    );
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings.iter().any(|f| f.verdict == Verdict::Unknown));
}
#[test]
fn false_postcondition_replays_only_active_nested_owned_payload() {
    let p = mir(
        "struct S{x:i64,flag:bool} enum R{Ok([S;2]),Err(S),Zero([S;0])} fn bad(r:R)->i64 requires{is_variant(r,R::Ok)&&payload(r,R::Ok,0)[0].x==7&&!payload(r,R::Ok,0)[0].flag&&payload(r,R::Ok,0)[1].x==9&&payload(r,R::Ok,0)[1].flag} ensures{result==0}{return payload(r,R::Ok,0)[0].x;}",
    );
    let r = verify(&p);
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("r".into(), "Ok".into()),
            ("r.Ok.0[0].x".into(), "7".into()),
            ("r.Ok.0[0].flag".into(), "false".into()),
            ("r.Ok.0[1].x".into(), "9".into()),
            ("r.Ok.0[1].flag".into(), "true".into())
        ]
    );
}
#[test]
fn mismatched_tag_never_leaks_canonical_inactive_default() {
    let p = mir(
        "struct S{x:i64} enum R{Ok(S),Err} fn bad(r:R)->i64 requires{is_variant(r,R::Err)}{return payload(r,R::Ok,0).x;}",
    );
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
}
#[test]
fn aggregate_equality_and_nominal_zero_payloads_reject_even_dead_mir() {
    let mut p =
        mir("struct S{x:i64} enum R{Ok([S;0]),Err} fn f(r:R)->bool{return is_variant(r,R::Err);}");
    let arg = p.functions[0].params[0];
    let t = p.functions[0].locals[arg].ty.clone();
    let e = Expr {
        ty: t,
        kind: ExprKind::Local(arg),
    };
    p.functions[0].requires.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(BinOp::Eq, Box::new(e.clone()), Box::new(e)),
    });
    assert!(verify(&p).verified.is_none());
    p.functions[0].requires.clear();
    p.functions[0].locals.push(Local {
        name: "dead".into(),
        mutable: false,
        ty: Ty::Sum {
            name: "Other".into(),
            variants: vec![(
                "V".into(),
                vec![Ty::Array(
                    Box::new(Ty::Record {
                        name: "S".into(),
                        fields: vec![("x".into(), Ty::Bool)],
                    }),
                    0,
                )],
            )],
        },
    });
    assert!(verify(&p).verified.is_none());
}
#[test]
fn exact_portable_replay_for_simple_aggregate_payload_projection() {
    let p = good(
        "struct S{x:i64} enum R{Ok(S),Err} #[total] fn get(r:R)->i64 requires{is_variant(r,R::Ok)} ensures{result==payload(old(r),R::Ok,0).x}{return payload(r,R::Ok,0).x;}",
    );
    let certificate =
        rable_logic::generate_portable(&p).expect("portable linear field verification");
    assert!(rable_logic::check_portable(&p, &certificate).is_ok());
}
#[test]
fn loop_havoc_reestablishes_exact_tag_and_payload_invariant() {
    good(
        "struct S{x:u8} enum R{Ok(S),Err} #[total] fn f(n:u8)->u8 ensures{result==0}{let mut v=R::Ok(new S{x:n});let mut i=n;while i>0 invariant{is_variant(v,R::Ok)&&payload(v,R::Ok,0).x==i} decreases{i}{i=i-1;v=R::Ok(new S{x:i});}return payload(v,R::Ok,0).x;}",
    );
}

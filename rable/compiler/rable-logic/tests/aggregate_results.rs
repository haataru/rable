use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{Expr, ExprKind, Program, Statement, Terminator, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn check(src: &str) -> Report {
    verify(&mir(src))
}
fn good(src: &str) {
    let r = check(src);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
}
const PACKET: &str = "struct P { x:i8, tag:u16, ok:bool }";
fn records(src: &str) -> String {
    format!("{PACKET}\n{src}")
}

#[test]
fn aggregate_array_postconditions_and_independent_result_values() {
    good(
        "#[total] fn copy(a:[i8;3])->[i8;3] ensures{forall k:i64 in 0..3 {result[k]==old(a)[k]}} {return a;} fn f(a:[i8;3])->i8 ensures{result==a[1]} {let mut b:[i8;3]=copy(a);let c:[i8;3]=copy(b);b[1]=0;return c[1];}",
    );
}
#[test]
fn result_record_is_nominal_heterogeneous_value() {
    good(&records(
        "#[total] fn copy(a:P)->P ensures{result.x==old(a).x && result.tag==a.tag && result.ok==a.ok}{return new P {ok:a.ok,tag:a.tag,x:a.x};} fn f(a:P)->i8 ensures{result==a.x}{return copy(a).x;}",
    ));
    good(&records(
        "#[total] fn make(x:i8)->P ensures{result.x==x && result.tag==1 && result.ok}{return new P{x:x,tag:1,ok:true};} fn main()->i8 ensures{result==(-2)}{let first:P=make(-2);let second:P=make(3);return first.x;}",
    ));
}
#[test]
fn aggregate_result_can_be_passed_onward_and_directly_indexed() {
    good(
        "#[total] fn make(x:u16)->[u16;2] ensures{result[0]==x && result[1]==2}{return [x,2];} #[total] fn get(a:[u16;2])->u16 ensures{result==a[0]}{return a[0];} fn f(x:u16)->u16 ensures{result==x}{return get(make(x));}",
    );
    good(
        "#[total] fn make(x:u16)->[u16;2] ensures{result[0]==x && result[1]==2}{return [x,2];} fn f(x:u16)->u16 ensures{result==x}{return make(x)[0];}",
    );
}
#[test]
fn empty_return_and_mixed_argument_shape() {
    good(
        "#[total] fn empty()->[bool;0] ensures{result.len()==0}{return [];} #[total] fn consume(a:[bool;0],x:i8)->i8 ensures{result==x}{return x;} fn f(x:i8)->i8 ensures{result==x}{return consume(empty(),x);}",
    );
}
#[test]
fn false_record_result_contract_blocks_callers_with_replayed_counterexample() {
    let r = check(&records(
        "#[total] fn bad(p:P)->P ensures{result.x==7}{return p;} fn f(p:P)->i8 ensures{result==7}{return bad(p).x;}",
    ));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(f.function, "bad");
    assert_eq!(f.counterexample.len(), 3);
    assert_ne!(
        f.counterexample.iter().find(|(k, _)| k == "p.x").unwrap().1,
        "7"
    );
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "f" && f.obligation.contains("was not admitted"))
    );
}
#[test]
fn insufficient_aggregate_result_contract_is_inconclusive_not_fake_witness() {
    let r = check(
        "#[total] fn copy(a:[i8;2])->[i8;2] {return a;} fn f(a:[i8;2])->i8 ensures{result==a[0]} {return copy(a)[0];}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "f" && f.verdict == Verdict::Unknown)
    );
    assert!(r.findings.iter().all(|f| f.counterexample.is_empty()));
}
#[test]
fn false_caller_post_replays_actual_distinct_aggregate_results() {
    let r = check(&records(
        "#[total] fn make(x:i8)->P ensures{result.x==x}{return new P{x:x,ok:true,tag:0};} fn f(x:i8)->i8 requires{x==7} ensures{result==8}{return make(x).x;}",
    ));
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.function == "f"
            && f.verdict == Verdict::Refuted
            && f.counterexample == [("x".into(), "7".into())]),
        "{:?}",
        r.findings
    );
}
#[test]
fn returned_record_fields_are_linear_certificate_eligible() {
    let p = mir(&records(
        "#[total] fn make(x:i8)->P ensures{result.x==x}{return new P{x:x,ok:true,tag:0};} fn f(x:i8)->i8 ensures{result==x}{return make(x).x;}",
    ));
    let c = certify_linear(&p).expect("linear proof of field contract across aggregate return");
    assert!(!c.certificates().is_empty());
}
#[test]
fn hidden_result_pointer_word_is_counted_in_signature_bound() {
    let mut p = mir(
        "#[total] fn make(a:[i8;16],b:[i8;15])->[i8;1] ensures{result[0]==a[0]} {return [a[0]];} fn f(a:[i8;16],b:[i8;15])->i8 ensures{result==a[0]} {return make(a,b)[0];}",
    );
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let helper = &mut p.functions[0];
    let id = helper.locals.len();
    helper.locals.push(rable_mir::Local {
        name: "extra".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    helper.params.push(id);
    for b in &mut p.functions[1].blocks {
        for s in &mut b.statements {
            if let Statement::Call { args, .. } = s {
                args.push(Expr {
                    ty: Ty::Bool,
                    kind: ExprKind::Bool(true),
                });
            }
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("<=32 ABI words"));
}
#[test]
fn malformed_aggregate_return_types_and_shapes_rejected() {
    let p = mir("#[total] fn make()->[i8;2] ensures{result[0]==1}{return [1,2];}");
    for ty in [
        Ty::Array(Box::new(Ty::I8), 17),
        Ty::Array(Box::new(Ty::Array(Box::new(Ty::I8), 1)), 2),
    ] {
        let mut bad = p.clone();
        bad.functions[0].ret = ty;
        assert!(verify(&bad).verified.is_none());
    }
    let mut bad = p.clone();
    bad.functions[0].name = "main".into();
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    bad.functions[0].total = false;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    bad.functions[0].blocks[0].terminator = Terminator::Return(Expr {
        ty: Ty::Array(Box::new(Ty::I8), 2),
        kind: ExprKind::Array(vec![Expr {
            ty: Ty::I8,
            kind: ExprKind::Int(1),
        }]),
    });
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn nominal_result_type_mismatch_is_not_layout_coercion() {
    let mut p = mir(
        "struct A{x:i8} struct B{x:i8} #[total] fn make(a:A)->A ensures{result.x==a.x}{return a;} fn f(a:A,b:B)->i8{return make(a).x;}",
    );
    let f = &mut p.functions[1];
    let bty = f.locals[f.params[1]].ty.clone();
    for block in &mut f.blocks {
        for st in &mut block.statements {
            if let Statement::Call { dest, .. } = st {
                f.locals[*dest].ty = bty.clone();
            }
        }
    }
    assert!(verify(&p).verified.is_none());
}

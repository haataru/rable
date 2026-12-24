use rable_logic::{Report, Verdict, verify};
use rable_mir::{Expr, ExprKind, Place, Program, Statement, Ty, lower};

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn admits(src: &str) -> Report {
    let r = verify(&mir(src));
    assert!(r.verified.is_some(), "{:?}", r.findings);
    r
}

const SEARCH: &str = r#"
#[total]
fn search(table: [i64;4], needle: i64)->i64
requires {table[0]<=table[1] && table[1]<=table[2] && table[2]<=table[3]}
ensures {0<=result && result<=4}
ensures {forall k:i64 in 0..result {table[k]<needle}}
ensures {forall k:i64 in result..4 {table[k]>=needle}} {
    let mut lo:i64=0;
    let mut hi:i64=4;
    while lo<hi
       invariant {0<=lo && lo<=hi && hi<=4}
       invariant {forall k:i64 in 0..lo {table[k]<needle}}
       invariant {forall k:i64 in hi..4 {table[k]>=needle}}
       decreases {hi-lo}
    {
        let mid:i64=lo+(hi-lo)/2;
        if table[mid]<needle {lo=mid+1;} else {hi=mid;}
    }
    return lo;
}"#;

#[test]
fn arbitrary_sorted_arrays_verified_across_call_boundary() {
    let caller = r#"
    #[total] fn forwarded(a:[i64;4], n:i64)->i64
    requires {a[0]<=a[1] && a[1]<=a[2] && a[2]<=a[3]}
    ensures {0<=result && result<=4}
    ensures {forall i:i64 in 0..result {a[i]<n}}
    ensures {forall i:i64 in result..4 {a[i]>=n}} {
        return search(a,n);
    }
    fn main()->i64 ensures{result==2} {return forwarded([1,1,6,9],6);}
    "#;
    admits(&format!("{caller}\n{SEARCH}"));
}
#[test]
fn unsorted_array_precondition_has_concrete_input() {
    let caller = "fn caller(a:[i64;4])->i64 {return search(a,3);}";
    let r = verify(&mir(&format!("{caller}\n{SEARCH}")));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.function == "caller" && f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("replayed array input witness: {:?}", r.findings));
    assert!(f.obligation.contains("call search requires"));
    let v: Vec<i64> = f
        .counterexample
        .iter()
        .map(|(_, x)| x.parse().unwrap())
        .collect();
    assert_eq!(v.len(), 4);
    assert!(v.windows(2).any(|p| p[0] > p[1]), "{v:?}");
}
#[test]
fn callee_array_postcondition_is_independently_verified() {
    let r = verify(&mir(
        "fn main()->i64 ensures{result==7} {return bad([0,5]);} #[total] fn bad(a:[i64;2])->i64 ensures{result==a[0]+7} {return a[0];}",
    ));
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "bad" && f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "main" && f.obligation.contains("was not admitted"))
    );
}
#[test]
fn immutable_snapshot_survives_helper_local_copy_mutation() {
    admits(
        "fn caller(a:[i64;2])->i64 ensures{a[0]==old(a)[0] && a[1]==old(a)[1]} ensures{result==99} {return copy_edit(a);} #[total] fn copy_edit(a:[i64;2])->i64 ensures{a[0]==old(a)[0] && a[1]==old(a)[1]} ensures{result==99} {let mut b:[i64;2]=a;b[0]=99;return b[0];}",
    );
}
#[test]
fn old_array_element_substitution_uses_copied_argument() {
    admits(
        "fn caller(a:[u64;3],i:u64)->u64 requires{i<3} ensures{result==a[i]} {return at(a,i);} #[total] fn at(a:[u64;3],i:u64)->u64 requires{i<3} ensures{result==old(a)[i]} {return a[i];}",
    );
}
#[test]
fn mixed_scalar_bool_and_empty_array_values() {
    admits(
        "fn main()->bool ensures{result} {return mixed(1,[false,true],2,[]);} #[total] fn mixed(i:i64, a:[bool;2], n:i64, e:[u64;0])->bool requires{0<=i && i<2} ensures{result== (a[i] && n==2 && e.len()==0)} {return a[i] && n==2 && e.len()==0;}",
    );
}
#[test]
fn immutable_array_parameter_write_rejected_from_constructed_mir() {
    let mut p = mir("fn f()->i64{return at([1,2]);} #[total] fn at(a:[i64;2])->i64{return a[0];}");
    let h = &mut p.functions[1];
    let id = h.params[0];
    h.blocks[0].statements.push(Statement::Assign {
        place: Place::Index {
            local: id,
            index: Expr {
                ty: Ty::I64,
                kind: ExprKind::Int(0),
            },
        },
        value: Expr {
            ty: Ty::I64,
            kind: ExprKind::Int(5),
        },
    });
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("writes its parameter"));
}
#[test]
fn array_shape_lie_is_not_an_admissible_call() {
    let mut p = mir("fn f()->i64{return at([1,2]);} #[total] fn at(a:[i64;2])->i64{return a[0];}");
    for s in &mut p.functions[0].blocks[0].statements {
        if let Statement::Call { args, .. } = s {
            args[0].ty = Ty::Array(Box::new(Ty::I64), 3);
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("arguments must match"));
}

#[test]
fn flattened_abi_accepts_exact_limit_and_rejects_one_more() {
    let mut p = mir(
        "fn f(a:[i64;16], b:[i64;16])->i64 {return h(a,b);} #[total] fn h(a:[i64;16], b:[i64;16])->i64 ensures{result==a[0]} {return a[0];}",
    );
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let helper = &mut p.functions[1];
    let pid = helper.locals.len();
    helper.locals.push(rable_mir::Local {
        name: "extra".into(),
        ty: Ty::I64,
        mutable: false,
    });
    helper.params.push(pid);
    for s in &mut p.functions[0].blocks[0].statements {
        if let Statement::Call { args, .. } = s {
            args.push(Expr {
                ty: Ty::I64,
                kind: ExprKind::Int(0),
            });
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("<=32 ABI words"));
}
#[test]
fn oversized_nested_and_duplicate_parameter_signatures_fail_closed() {
    let p = mir("fn f(a:[i64;16])->i64{return h(a);} #[total] fn h(a:[i64;16])->i64{return a[0];}");
    for ty in [
        Ty::Array(Box::new(Ty::I64), 17),
        Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 2)), 2),
    ] {
        let mut malformed = p.clone();
        let param = malformed.functions[1].params[0];
        malformed.functions[1].locals[param].ty = ty.clone();
        let r = verify(&malformed);
        assert!(r.verified.is_none());
        assert!(
            r.findings[0]
                .obligation
                .contains("invalid immutable value signature")
        );
    }
    let mut duplicate = p;
    let param = duplicate.functions[1].params[0];
    duplicate.functions[1].params.push(param);
    let r = verify(&duplicate);
    assert!(r.verified.is_none());
    assert!(
        r.findings[0]
            .obligation
            .contains("invalid immutable value signature")
    );
}

use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{Expr, ExprKind, Program, Statement, Ty, lower};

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
const BOX: &str = "struct Box<T> { value:T }";
fn boxed(src: &str) -> String {
    format!("{BOX}\n{src}")
}

#[test]
fn separate_signed_unsigned_instances_are_independently_admitted() {
    let p = mir(&boxed(
        "fn signed(b:Box<i8>)->i16 ensures{result==cast::<i16>(b.value)} {return cast::<i16>(b.value);} fn unsigned(b:Box<u8>)->u16 ensures{result==cast::<u16>(b.value)} {return cast::<u16>(b.value);} fn main()->i16 ensures{result==(-7)} {let a:Box<i8> =new Box<i8>{value:-7};let b:Box<u8> =new Box<u8>{value:255};return signed_entry(a);} #[total] fn signed_entry(b:Box<i8>)->i16 ensures{result==cast::<i16>(b.value)} {return cast::<i16>(b.value);}",
    ));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let s = p.functions.iter().find(|f| f.name == "signed").unwrap();
    let u = p.functions.iter().find(|f| f.name == "unsigned").unwrap();
    let (a, b) = (&s.locals[s.params[0]].ty, &u.locals[u.params[0]].ty);
    let Ty::Record {
        name: n1,
        fields: f1,
    } = a
    else {
        panic!("expected concrete nominal record")
    };
    let Ty::Record {
        name: n2,
        fields: f2,
    } = b
    else {
        panic!("expected concrete nominal record")
    };
    assert_ne!(n1, n2);
    assert_eq!(f1, &[("value".into(), Ty::I8)]);
    assert_eq!(f2, &[("value".into(), Ty::U8)]);
    let helper = p
        .functions
        .iter()
        .find(|f| f.name == "signed_entry")
        .unwrap();
    assert_eq!(a, &helper.locals[helper.params[0]].ty);
}
#[test]
fn heterogenous_pair_with_swapped_type_args_has_distinct_nominal_layout() {
    let src = "struct Pair<A,B> { left:A, right:B } fn f(a:Pair<i8,bool>,b:Pair<bool,i8>)->i8 requires{a.right && b.left} ensures{result==a.left}{if a.right && b.left{return a.left;}else{return b.right;}}";
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let f = &p.functions[0];
    let (a, b) = (&f.locals[f.params[0]].ty, &f.locals[f.params[1]].ty);
    assert_ne!(a, b);
    let Ty::Record {
        name: n1,
        fields: f1,
    } = a
    else {
        panic!("expected pair")
    };
    let Ty::Record {
        name: n2,
        fields: f2,
    } = b
    else {
        panic!("expected pair")
    };
    assert_ne!(n1, n2);
    assert_eq!(f1, &[("left".into(), Ty::I8), ("right".into(), Ty::Bool)]);
    assert_eq!(f2, &[("left".into(), Ty::Bool), ("right".into(), Ty::I8)]);
}
#[test]
fn aggregate_result_contract_and_copy_old_snapshot_are_instantiated() {
    good(&boxed(
        "#[total] fn copy(b:Box<i8>)->Box<i8> ensures{result.value==old(b).value}{return new Box<i8>{value:b.value};} fn f(b:Box<i8>)->i8 ensures{result==old(b).value}{let mut a:Box<i8> =copy(b);let saved:Box<i8> =a;a=new Box<i8>{value:8};return saved.value;}",
    ));
}
#[test]
fn concrete_generic_field_overflow_witness_has_field_name_and_correct_width() {
    for (ty, hi) in [("i8", "127"), ("u8", "255")] {
        let r = check(&boxed(&format!(
            "fn f(b:Box<{ty}>)->{ty}{{return b.value+1;}}"
        )));
        assert!(r.verified.is_none());
        let f = r
            .findings
            .iter()
            .find(|f| f.verdict == Verdict::Refuted)
            .unwrap_or_else(|| panic!("{:?}", r.findings));
        assert_eq!(f.counterexample, [("b.value".into(), hi.into())]);
    }
}
#[test]
fn generic_record_linear_field_contract_is_certifiable() {
    let p = mir(&boxed(
        "#[total] fn same(b:Box<u16>)->Box<u16> ensures{result.value==b.value}{return b;} fn f(b:Box<u16>)->u16 requires{b.value<100} ensures{result==b.value+1}{return same(b).value+1;}",
    ));
    let c = certify_linear(&p).expect("ordinary linear record-field obligations");
    assert!(!c.certificates().is_empty());
}
#[test]
fn generic_template_with_scalar_fixed_fields_and_boolean_type_argument() {
    good(
        "struct Flagged<T>{ value:T, flag:bool } #[total] fn copy(v:Flagged<bool>)->Flagged<bool> ensures{result.value==v.value && result.flag==v.flag}{return v;} fn f(v:Flagged<bool>)->bool ensures{result==(v.value && v.flag)}{let w:Flagged<bool> =copy(v);return w.value && w.flag;}",
    );
}
#[test]
fn structurally_equal_phantom_instantiations_remain_nominally_distinct() {
    let mut p = mir(
        "struct Marker<T>{ value:i8 } fn caller(x:Marker<i8>,y:Marker<u8>)->i8{return helper(x);} #[total] fn helper(x:Marker<i8>)->i8 ensures{result==x.value}{return x.value;}",
    );
    let f = p.functions.iter_mut().find(|f| f.name == "caller").unwrap();
    let y = f.params[1];
    let other = f.locals[y].ty.clone();
    let (
        Ty::Record {
            name: a,
            fields: af,
        },
        Ty::Record {
            name: b,
            fields: bf,
        },
    ) = (&f.locals[f.params[0]].ty, &other)
    else {
        panic!("expected records")
    };
    assert_ne!(a, b);
    assert_eq!(af, bf);
    for block in &mut f.blocks {
        for stmt in &mut block.statements {
            if let Statement::Call { args, .. } = stmt {
                args[0] = Expr {
                    ty: other.clone(),
                    kind: ExprKind::Local(y),
                };
            }
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("arguments must match"))
    );
}
#[test]
fn forged_monomorphized_name_cannot_change_field_layout() {
    let p = mir(&boxed("fn f(b:Box<i8>)->i8{return b.value;}"));
    let mut bad = p;
    let f = &mut bad.functions[0];
    let Ty::Record { name, fields: _ } = &f.locals[f.params[0]].ty else {
        panic!("expected record")
    };
    f.locals.push(rable_mir::Local {
        name: "forged".into(),
        mutable: false,
        ty: Ty::Record {
            name: name.clone(),
            fields: vec![("value".into(), Ty::U8)],
        },
    });
    let r = verify(&bad);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("conflicting layouts"));
}

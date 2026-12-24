use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?} in {src}"
    );
}
const MUTATE: &str =
    "#[total] fn mutate(r:&mut [i64;2])->i64 ensures {(*r)[0]==7} {(*r)[0]=7;return 7;}";
const MUT_VALUE: &str = "#[total] fn after(r:&mut [i64;2],x:i64)->i64 {return x;}";
const SHARED_VALUE: &str = "#[total] fn observe(r:&[i64;2],x:i64)->i64 {return x;}";
const VALUE_MUT: &str = "#[total] fn before(x:i64,r:&mut [i64;2])->i64{return x;}";
const ARRAY_MUT: &str =
    "#[total] fn array_before(copy:[i64;2],r:&mut [i64;2])->i64{return copy[0];}";

#[test]
fn actual_reference_store_and_old_snapshot_use_distinct_mir_nodes() {
    let p=lower_src("#[total] fn bump(r:&mut [i64;2])->i64 ensures {(*r)[0]==old(*r)[0]+1} {(*r)[0]=(*r)[0]+1;return (*r)[0];} fn main()->i64{let mut a:[i64;2]=[4,5];let x=bump(&mut a);return a[0];}").unwrap();
    let f = &p.functions[0];
    let root = &p.functions[1];
    let param = &f.locals[0];
    assert_eq!(param.ty.borrowed_array(), Some((&Ty::I64, 2, true)));
    assert!(!param.mutable);
    assert!(f.blocks[0].statements.iter().any(|s| matches!(
        s,
        Statement::Assign {
            place: Place::DerefIndex { local: 0, .. },
            ..
        }
    )));
    let ExprKind::Binary(BinOp::Eq, left, right) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Index(base, ..) = &left.kind else {
        panic!()
    };
    assert!(matches!(&base.kind,ExprKind::Deref(r) if r.kind==ExprKind::Local(0)));
    let ExprKind::Binary(BinOp::Add, left, ..) = &right.kind else {
        panic!()
    };
    let ExprKind::Index(base, ..) = &left.kind else {
        panic!()
    };
    assert!(matches!(&base.kind,ExprKind::Deref(r) if r.kind==ExprKind::Old(0)));
    let owner = root.locals.iter().position(|l| l.name == "a").unwrap();
    assert!(root.blocks[0].statements.iter().any(|s|matches!(s,Statement::Call{function,args,..} if function=="bump"&&args[0].kind==ExprKind::Borrow{mutable:true,local:owner})));
    assert!(root.locals.iter().all(|l| !matches!(l.ty, Ty::Ref { .. })));
}
#[test]
fn lexical_exclusive_loan_can_authorize_transfer_and_resume_after_return() {
    lower_src(&format!("{MUTATE} fn main()->i64{{let mut a:[i64;2]=[1,2];if true{{let r=&mut a;let before=mutate(r);let after=mutate(r);(*r)[1]=before+after;}}return a[1];}}")).unwrap();
    let p=lower_src(&format!("{MUTATE} #[total] fn relay(r:&mut [i64;2])->i64{{let x=mutate(r);return (*r)[0]+mutate(r);}} fn main()->i64{{let mut a:[i64;2]=[0,0];return relay(&mut a);}}")).unwrap();
    let relay = &p.functions[1];
    let calls = relay.blocks[0]
        .statements
        .iter()
        .filter_map(|s| {
            if let Statement::Call { args, .. } = s {
                Some(&args[0])
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    assert!(
        calls
            .iter()
            .all(|arg| arg.kind == ExprKind::Local(0) && arg.ty == relay.locals[0].ty)
    );
}
#[test]
fn pending_argument_loans_cover_direct_reads_and_nested_mutating_calls() {
    let prefix = format!("{MUTATE} {MUT_VALUE} {SHARED_VALUE}");
    for (body, needle) in [
        (
            "let mut a:[i64;2]=[1,2];return after(&mut a,a[0]);",
            "call-argument reference reservation",
        ),
        (
            "let mut a:[i64;2]=[1,2];return observe(&a,mutate(&mut a));",
            "call-argument reference reservation",
        ),
        (
            "let mut a:[i64;2]=[1,2];return after(&mut a,mutate(&mut a));",
            "call-argument reference reservation",
        ),
        (
            "let mut a:[i64;2]=[1,2];let r=&mut a;return after(r,(*r)[0]);",
            "call-argument reference reservation",
        ),
        (
            "let mut a:[i64;2]=[1,2];let r=&mut a;return after(r,mutate(r));",
            "call-argument reference reservation",
        ),
    ] {
        fail(&format!("{prefix} fn main()->i64{{{body}}}"), needle);
    }
    fail(
        &format!("{prefix} #[total] fn f(r:&mut [i64;2])->i64{{return after(r,mutate(r));}}"),
        "call-argument reference reservation",
    );
    fail(
        &format!("{prefix} #[total] fn f(r:&mut [i64;2])->i64{{return after(r,(*r)[0]);}}"),
        "call-argument reference reservation",
    );
    lower_src(&format!("{prefix} fn main()->i64{{let mut a:[i64;2]=[1,2];let mut b:[i64;2]=[3,4];return after(&mut a,mutate(&mut b));}}")).unwrap();
    lower_src(&format!(
        "{prefix} fn main()->i64{{let mut a:[i64;2]=[1,2];return observe(&a,a[0]);}}"
    ))
    .unwrap();
}
#[test]
fn exact_alias_rules_and_mutability_for_owned_and_forwarded_refs() {
    let mut_pair = "#[total] fn pair(a:&mut [i64;2],b:&mut [i64;2])->i64{return 0;}";
    let mixed = "#[total] fn mixed(a:&[i64;2],b:&mut [i64;2])->i64{return 0;}";
    fail(
        &format!(
            "{mut_pair} fn main()->i64{{let mut a:[i64;2]=[1,2];return pair(&mut a,&mut a);}}"
        ),
        "call-argument reference reservation",
    );
    fail(
        &format!("{mixed} fn main()->i64{{let mut a:[i64;2]=[1,2];return mixed(&a,&mut a);}}"),
        "call-argument reference reservation",
    );
    fail(
        &format!("{mut_pair} #[total] fn f(r:&mut [i64;2])->i64{{return pair(r,r);}}"),
        "call-argument reference reservation",
    );
    fail(
        &format!("{MUTATE} fn main()->i64{{let mut a:[i64;2]=[1,2];let r=&a;return mutate(r);}}"),
        "shared lexical loan",
    );
    fail(
        &format!("{MUTATE} fn main()->i64{{let a:[i64;2]=[1,2];return mutate(&mut a);}}"),
        "exclusively borrow immutable",
    );
    fail(
        &format!(
            "{MUTATE} fn main()->i64{{let mut a:[i64;2]=[1,2];let r=&a;return mutate(&mut a);}}"
        ),
        "live shared loan",
    );
    fail(
        &format!("{MUTATE} #[total] fn f(r:&[i64;2])->i64{{return mutate(r);}}"),
        "expected Ref",
    );
    fail(
        &format!("{MUTATE} #[total] fn f(r:&mut [i64;2])->i64{{return mutate(&mut *r);}}"),
        "whole owned local array",
    );
    lower_src(&format!("{mut_pair} fn main()->i64{{let mut a:[i64;2]=[1,2];let mut b:[i64;2]=[3,4];return pair(&mut a,&mut b);}}")).unwrap();
    lower_src(&format!(
        "{mut_pair} #[total] fn f(a:&mut [i64;2],b:&mut [i64;2])->i64{{return pair(a,b);}}"
    ))
    .unwrap();
}
#[test]
fn earlier_by_value_actual_snapshots_precede_reference_activation_and_mutating_nested_calls() {
    let p=lower_src(&format!("{VALUE_MUT} {ARRAY_MUT} fn main()->i64{{let mut a:[i64;2]=[1,2];let x=before(a[0],&mut a);return x+array_before(a,&mut a);}}")).unwrap();
    let f = &p.functions[2];
    let st = &f.blocks[0].statements;
    let owner = f.locals.iter().position(|l| l.name == "a").unwrap();
    let pos = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="array_before"))
        .unwrap();
    let Statement::Call { args, .. } = &st[pos] else {
        panic!()
    };
    let ExprKind::Local(snapshot) = args[0].kind else {
        panic!()
    };
    assert_ne!(snapshot, owner);
    assert!(st[..pos].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(source),..}} if *id==snapshot&&*source==owner)));
    let p=lower_src(&format!("{MUTATE} #[total] fn keep(copy:[i64;2],x:i64)->i64{{return copy[0];}} fn main()->i64{{let mut a:[i64;2]=[1,2];return keep(a,mutate(&mut a));}}")).unwrap();
    let st = &p.functions[2].blocks[0].statements;
    let pos = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
        .unwrap();
    let args = st
        .iter()
        .find_map(|s| {
            if let Statement::Call { function, args, .. } = s
                && function == "keep"
            {
                Some(args)
            } else {
                None
            }
        })
        .unwrap();
    let ExprKind::Local(snapshot) = args[0].kind else {
        panic!()
    };
    assert!(st[..pos].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(_),..}} if *id==snapshot)));
}
#[test]
fn loop_mutations_and_invalid_whole_store_shapes_remain_explicit() {
    let p=lower_src(&format!("{MUTATE} #[total] fn looped(r:&mut [i64;2],n:u64)->i64{{let mut i:u64=0;while i<n invariant {{i<=n}} invariant {{(*r)[0]>=0}} decreases {{n-i}} {{let x=mutate(r);(*r)[1]=x;i=i+1;}}return (*r)[1];}}")).unwrap();
    let f = &p.functions[1];
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(
                s,
                Statement::Assign {
                    place: Place::DerefIndex { local: 0, .. },
                    ..
                }
            ))
    );
    assert!(f.blocks.iter().flat_map(|b|&b.statements).any(|s|matches!(s,Statement::Call{args,..} if args[0].kind==ExprKind::Local(0)&&args[0].ty.borrowed_array().is_some_and(|(_,_,m)|m))));
    fail(
        "#[total] fn f(r:&mut [i64;2])->i64{*r=[1,2];return 0;}",
        "whole-reference assignment",
    );
    fail(
        "#[total] fn f(r:&mut [i64;2])->i64{let copy=r;return 0;}",
        "not first-class",
    );
    fail(
        "#[total] fn f(r:&mut [i64;2])->&mut [i64;2]{return r;}",
        "references",
    );
    fail(
        "#[total] fn main(r:&mut [i64;2])->i64{return 0;}",
        "entrypoint cannot accept",
    );
}

#[test]
fn aggregate_expression_copies_preserve_source_order_before_mutating_indices_or_elements() {
    let p=lower_src(&format!("{MUTATE} #[total] fn copy_after(r:&mut [i64;2])->[i64;2]{{(*r)[0]=9;return *r;}} #[total] fn f(r:&mut [i64;2])->i64{{let mut b:[[i64;2];1]=[[0,0]];b[mutate(r)-7]=*r;let pair=[*r,copy_after(r)];return b[0][0]+pair[0][0];}}")).unwrap();
    let f = &p.functions[2];
    let st = &f.blocks[0].statements;
    for name in ["mutate", "copy_after"] {
        let at = st
            .iter()
            .position(|s| matches!(s,Statement::Call{function,..} if function==name))
            .unwrap();
        assert!(st[..at].iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Deref(ref_expr),..},..} if ref_expr.kind==ExprKind::Local(0))));
    }
    let mutate = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
        .unwrap();
    let copy_after = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="copy_after"))
        .unwrap();
    assert!(st[mutate+1..copy_after].iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Deref(ref_expr),..},..} if ref_expr.kind==ExprKind::Local(0))));
}

#[test]
fn binary_and_indexed_store_values_are_completed_before_nested_mutation() {
    let p=lower_src(&format!("{MUTATE} #[total] fn add(r:&mut [i64;2])->i64{{return (*r)[0]+mutate(r);}} #[total] fn set(r:&mut [i64;2])->i64{{(*r)[mutate(r)-7]=(*r)[0];return (*r)[0];}} fn main()->i64{{let mut a:[i64;2]=[1,2];let mut b:[i64;1]=[0];b[mutate(&mut a)-7]=a[0];return b[0];}}")).unwrap();
    // A prior scalar read is stored in a fresh immutable local before the
    // helper call. The consuming expression must refer to that local, not
    // read the updated referent again.
    for f in &p.functions[1..] {
        let st = &f.blocks[0].statements;
        let at = st
            .iter()
            .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
            .unwrap();
        let snapshot = st[..at]
            .iter()
            .find_map(|s| match s {
                Statement::Assign {
                    place: Place::Local(id),
                    value:
                        Expr {
                            kind: ExprKind::Index(..),
                            ..
                        },
                } => Some(*id),
                _ => None,
            })
            .expect("scalar index value snapshotted before call");
        assert!(!f.locals[snapshot].mutable);
        match f.name.as_str() {
            "add" => assert!(st[at+1..].iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Binary(BinOp::Add,left,_),..},..} if left.kind==ExprKind::Local(snapshot)))),
            "set" | "main" => assert!(st[at+1..].iter().any(|s|matches!(s,Statement::Assign{place:Place::Index{..}|Place::DerefIndex{..},value,..} if value.kind==ExprKind::Local(snapshot)))),
            _=>unreachable!(),
        }
    }
}

#[test]
fn deferred_scalar_expression_snapshots_include_unary_and_array_elements() {
    let src = "#[total] fn flip(r:&mut [bool;2])->bool{(*r)[0]=true;return true;} #[total] fn f(r:&mut [bool;2])->bool{let copy=[!(*r)[0],flip(r)];return copy[0];} #[total] fn g(r:&mut [bool;2])->bool{return !(*r)[0]==flip(r);}";
    let p = lower_src(src).unwrap();
    for f in &p.functions[1..] {
        let st = &f.blocks[0].statements;
        let at = st
            .iter()
            .position(|s| matches!(s,Statement::Call{function,..} if function=="flip"))
            .unwrap();
        let snapshot = st[..at]
            .iter()
            .find_map(|s| match s {
                Statement::Assign {
                    place: Place::Local(id),
                    value:
                        Expr {
                            kind: ExprKind::Unary(UnOp::Not, _),
                            ..
                        },
                } => Some(*id),
                _ => None,
            })
            .expect("compound value must complete before evaluation of later call");
        assert!(!f.locals[snapshot].mutable);
    }
}

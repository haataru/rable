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
const SET: &str = "#[total] fn set(r:&mut [i64],i:u64,v:i64)->() requires {i<(*r).len()} ensures {(*r)[i]==v&&(*r).len()==old(*r).len()} {(*r)[i]=v;}";
const MUTATE: &str = "#[total] fn mutate(r:&mut [i64;2])->u64{(*r)[0]=9;return 0;}";
const SLICE_MUTATE: &str =
    "#[total] fn change(r:&mut [i64])->u64 requires {(*r).len()>0} {(*r)[0]=7;return 0;}";

#[test]
fn slice_store_has_exact_u64_relative_guard_and_old_length_shape() {
    let p = lower_src(SET).unwrap();
    let f = &p.functions[0];
    assert_eq!(f.locals[0].ty.borrowed_slice(), Some((&Ty::I64, true)));
    assert!(!f.locals[0].mutable);
    let st = &f.blocks[0].statements;
    let Statement::Check {
        kind: CheckKind::Bounds,
        predicate,
        ..
    } = &st[0]
    else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Lt, idx, len) = &predicate.kind else {
        panic!()
    };
    assert_eq!(idx.ty, Ty::U64);
    assert_eq!(idx.kind, ExprKind::Local(1));
    let ExprKind::Len(base) = &len.kind else {
        panic!()
    };
    assert_eq!(base.ty, Ty::Slice(Box::new(Ty::I64)));
    assert!(matches!(&base.kind,ExprKind::Deref(r) if r.kind==ExprKind::Local(0)));
    let Statement::Assign {
        place: Place::DerefIndex { local, index },
        value,
    } = &st[1]
    else {
        panic!()
    };
    assert_eq!(*local, 0);
    assert_eq!(index, idx.as_ref());
    assert_eq!(value.kind, ExprKind::Local(2));
    let ExprKind::Binary(BinOp::And, _, eq) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, current, old) = &eq.kind else {
        panic!()
    };
    assert!(matches!(&current.kind,ExprKind::Len(b) if b.kind==base.kind));
    assert!(
        matches!(&old.kind,ExprKind::Len(b) if matches!(&b.kind,ExprKind::Deref(r) if r.kind==ExprKind::Old(0)))
    );
    assert_eq!(f.ret, Ty::Unit);
    assert!(f.locals.iter().all(|l| !matches!(l.ty, Ty::Slice(..))));
}

#[test]
fn direct_and_lexical_exclusive_calls_and_exact_forwarding() {
    let p=lower_src(&format!("{SET} #[total] fn relay(r:&mut [i64],i:u64,v:i64)->() requires{{i<(*r).len()}} {{set(r,i,v);}} fn main()->i64{{let mut a:[i64;4]=[0,1,2,3];if true{{let s=&mut a[1..3];relay(s,0,9);relay(s,1,8);}}relay(&mut a[2..4],1,7);return a[1]+a[2]+a[3];}}")).unwrap();
    let f = &p.functions[1];
    assert!(f.blocks[0].statements.iter().any(|s|matches!(s,Statement::Call{function,args,dest} if function=="set"&&args[0].kind==ExprKind::Local(0)&&args[0].ty.borrowed_slice()==Some((&Ty::I64,true))&&f.locals[*dest].ty==Ty::Unit)));
    let main = &p.functions[2];
    let owner = main.locals.iter().position(|l| l.name == "a").unwrap();
    let mut args = vec![];
    for block in &main.blocks {
        for (i, s) in block.statements.iter().enumerate() {
            let Statement::Call {
                function,
                args: actuals,
                ..
            } = s
            else {
                continue;
            };
            assert_eq!(function, "relay");
            let ExprKind::BorrowSlice { local, start, len } = &actuals[0].kind else {
                panic!()
            };
            assert_eq!(*local, owner);
            assert_eq!(actuals[0].ty.borrowed_slice(), Some((&Ty::I64, true)));
            let ExprKind::Local(l) = len.kind else {
                panic!()
            };
            let ExprKind::Local(s) = start.kind else {
                panic!()
            };
            assert!(!main.locals[l].mutable && !main.locals[s].mutable);
            assert!(block.statements[..i].iter().any(|st|matches!(st,Statement::Check{kind:CheckKind::Bounds,predicate:Expr{kind:ExprKind::Binary(BinOp::Le,left,right),..},..} if left.kind==len.kind && right.kind==ExprKind::Int(MAX_SHARED_SLICE_LEN as i128))));
            args.push((s, l));
        }
    }
    assert_eq!(args.len(), 3);
    assert_eq!(args[0], args[1]); // lexical view reused unchanged
    assert_ne!(args[1], args[2]); // distinct direct captured extent
    assert!(
        main.locals
            .iter()
            .all(|l| !matches!(l.ty, Ty::Ref { .. } | Ty::Slice(..)))
    );
}

#[test]
fn reserving_exclusive_views_forbids_alias_and_later_owner_access() {
    let pair = "#[total] fn pair(a:&mut [i64],b:&mut [i64])->(){}";
    fail(
        &format!("{pair} fn main(){{let mut a:[i64;2]=[1,2];pair(&mut a[0..1],&mut a[1..2]);}}"),
        "live call-argument reference reservation",
    );
    fail(
        &format!("{pair} #[total] fn f(r:&mut [i64]){{pair(r,r);}}"),
        "live call-argument reference reservation",
    );
    fail(
        &format!("{pair} fn main(){{let mut a:[i64;2]=[1,2];let s=&mut a[0..1];pair(s,s);}}"),
        "live call-argument reference reservation",
    );
    let mixed = "#[total] fn mix(s:&[i64],m:&mut [i64])->(){}";
    fail(
        &format!("{mixed} fn main(){{let mut a:[i64;2]=[1,2];mix(&a[0..1],&mut a[1..2]);}}"),
        "live call-argument reference reservation",
    );
    let fixed = "#[total] fn mix(s:&mut [i64],m:&[i64;2])->(){}";
    fail(
        &format!("{fixed} fn main(){{let mut a:[i64;2]=[1,2];mix(&mut a[0..1],&a);}}"),
        "live call-argument reference reservation",
    );
    fail(
        &format!(
            "{SET} {MUTATE} fn main(){{let mut a:[i64;2]=[1,2];set(&mut a[0..2],mutate(&mut a),7);}}"
        ),
        "live call-argument reference reservation",
    );
    fail(
        &format!("{SET} fn main(){{let mut a:[i64;2]=[1,2];set(&mut a[0..2],0,a[0]);}}"),
        "live call-argument reference reservation",
    );
    lower_src(&format!("{mixed} fn main(){{let a:[i64;2]=[1,2];let mut b:[i64;2]=[1,2];mix(&a[0..1],&mut b[1..2]);}}")).unwrap();
    lower_src(&format!("{SET} {MUTATE} fn main(){{let mut a:[i64;2]=[1,2];let mut b:[i64;2]=[1,2];set(&mut a[0..2],mutate(&mut b),7);}}")).unwrap();
}

#[test]
fn rhs_snapshot_precedes_effectful_index_and_range_endpoints_precede_activation() {
    let p=lower_src(&format!("{SLICE_MUTATE} #[total] fn f(r:&mut [i64])->() requires{{(*r).len()>0}} {{(*r)[change(r)]=(*r)[0];}}")).unwrap();
    let f = &p.functions[1];
    let st = &f.blocks[0].statements;
    let call = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="change"))
        .unwrap();
    let snapshot = st[..call]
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
        .unwrap();
    assert!(st[call+1..].iter().any(|s|matches!(s,Statement::Assign{place:Place::DerefIndex{local:0,..},value,..} if value.kind==ExprKind::Local(snapshot))));
    let p = lower_src(&format!(
        "{SET} {MUTATE} fn main(){{let mut a:[i64;2]=[1,2];set(&mut a[mutate(&mut a)..2],0,6);}}"
    ))
    .unwrap();
    let st = &p.functions[2].blocks[0].statements;
    let first = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
        .unwrap();
    let set = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="set"))
        .unwrap();
    assert!(first < set);
    assert!(st[first + 1..set].iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Bounds,
            ..
        }
    )));
}

#[test]
fn exclusive_slice_shape_and_mode_restrictions_fail_closed() {
    for (s, n) in [
        (
            "#[total] fn main(r:&mut [i64])->(){}",
            "entrypoint cannot accept",
        ),
        ("fn f(r:&mut [i64])->(){}", "explicitly #[total]"),
        ("#[total] fn f(mut r:&mut [i64])->(){}", "must be immutable"),
        (
            "#[total] fn f(r:&mut [[i64;1]])->(){}",
            "only shared or exclusive",
        ),
        (
            "#[total] fn f(r:&mut [i64])->(){let x=*r;}",
            "unsized slice values",
        ),
        (
            "#[total] fn f(r:&mut [i64])->(){let x=r;}",
            "not first-class",
        ),
        (
            "#[total] fn f(r:&mut [i64])->&mut [i64]{return r;}",
            "references and unsized slices",
        ),
        (
            "#[total] fn f(r:&mut [i64])->(){*r=[1,2];}",
            "whole-reference assignment",
        ),
        (
            "#[total] fn f(r:&mut [i64],i:i64)->(){(*r)[i]=1;}",
            "expected U64",
        ),
        (
            "#[total] fn f(r:&mut [i64])->(){let x=&mut r;}",
            "cannot be reborrowed",
        ),
        (
            "#[total] fn f(r:&mut [i64])->(){let x=&mut (*r)[0..1];}",
            "whole owned local array",
        ),
        (
            "#[total] fn f(r:&[i64])->(){(*r)[0]=1;}",
            "cannot write through a shared slice",
        ),
    ] {
        fail(s, n);
    }
    let read = "#[total] fn read(r:&[i64])->(){}";
    fail(
        &format!("{read} #[total] fn f(r:&mut [i64]){{read(r);}}"),
        "expected Ref",
    );
    fail(
        &format!("{SET} #[total] fn f(r:&[i64]){{set(r,0,1);}}"),
        "expected Ref",
    );
    fail(
        &format!("{SET} fn f(a:[i64;2]){{set(&mut a[0..1],0,1);}}"),
        "exclusively borrow immutable",
    );
    fail(
        &format!("{SET} fn f(mut a:[i64;2]){{let s=&a[0..1];set(s,0,1);}}"),
        "shared lexical slice",
    );
    fail(
        &format!("{SET} fn f(mut a:[u64;2]){{set(&mut a[0..1],0,1);}}"),
        "expected I64",
    );
    fail(
        &format!("{SET} fn f(mut a:[i64;2]){{set(&mut a,0,1);}}"),
        "explicit mutable range borrow",
    );
    fail(
        &format!("{SET} fn f(mut a:[i64;2]){{set(&a[0..1],0,1);}}"),
        "explicit mutable range borrow",
    );
}
#[test]
fn empty_and_max_extent_abi_and_loop_annotations() {
    lower_src(
        "#[total] fn empty(r:&mut [u8])->() {} fn main(){let mut a:[u8;0]=[];empty(&mut a[0..0]);}",
    )
    .unwrap();
    lower_src(
        "#[total] fn clear(r:&mut [bool])->() {} fn f(mut a:[bool;256]){clear(&mut a[192..256]);}",
    )
    .unwrap();
    fail(
        "#[total] fn clear(r:&mut [bool])->() {} fn f(mut a:[bool;257]){clear(&mut a[0..1]);}",
        "backing array length exceeds 256",
    );
    let params = (0..16)
        .map(|i| format!("s{i}:&mut [i64]"))
        .collect::<Vec<_>>()
        .join(",");
    lower_src(&format!("#[total] fn f({params}){{}}")).unwrap();
    fail(&format!("#[total] fn f({params},x:u8){{}}"), "exceeds 32");
    let p=lower_src("#[total] fn clear(r:&mut [u16])->() ensures{(*r).len()==old(*r).len()} {let mut i:u64=0;while i<(*r).len() invariant{i<=(*r).len()} decreases{(*r).len()-i}{(*r)[i]=0;i=i+1;}}").unwrap();
    assert!(p.functions[0].blocks.iter().any(|b| b.decreases.is_some()));
    assert!(
        p.functions[0]
            .blocks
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
}

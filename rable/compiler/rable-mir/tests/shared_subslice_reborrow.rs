use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src)?)
}
const FIRST: &str = "#[total] fn first(r:&[i64])->i64 requires {0<(*r).len()} ensures {result==(*r)[0]} {return (*r)[0];}";
const SIZE: &str =
    "#[total] fn size(r:&[i64])->u64 ensures {result==(*r).len()} {return (*r).len();}";
const WINDOW: &str = "#[total] fn window(r:&[i64],lo:u64,hi:u64)->i64 requires {lo<hi && hi<=(*r).len()} ensures {result==(*r)[lo]} {return first(&(*r)[lo..hi]);}";

#[test]
fn shared_subslice_actual_relative_bounds_and_captured_extent() {
    let source = format!(
        "{FIRST} {WINDOW} fn main()->i64{{let a:[i64;4]=[10,20,30,40];return window(&a[1..4],1,2);}}"
    );
    let p = lower_src(&source).unwrap();
    let f = p.functions.iter().find(|f| f.name == "window").unwrap();
    let statements = &f.blocks[0].statements;
    let (call, args) = statements
        .iter()
        .enumerate()
        .find_map(|(i, s)| match s {
            Statement::Call { function, args, .. } if function == "first" => Some((i, args)),
            _ => None,
        })
        .unwrap();
    let ExprKind::BorrowSharedSubslice { parent, start, len } = &args[0].kind else {
        panic!("expected shared subslice actual")
    };
    assert_eq!(*parent, 0);
    assert_eq!(args[0].ty, f.locals[*parent].ty);
    assert_eq!(args[0].ty.shared_slice(), Some(&Ty::I64));
    let ExprKind::Local(start_id) = start.kind else {
        panic!("start not captured")
    };
    let ExprKind::Local(len_id) = len.kind else {
        panic!("len not captured")
    };
    assert!(!f.locals[start_id].mutable && !f.locals[len_id].mutable);
    assert_eq!(start.ty, Ty::U64);
    assert_eq!(len.ty, Ty::U64);
    assert!(statements[..call].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value} if *id==start_id&&value.kind==ExprKind::Local(1))));
    let (end_id, subpos) = statements[..call]
        .iter()
        .enumerate()
        .find_map(|(i, s)| {
            if let Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Binary(BinOp::Sub, hi, lo),
                        ..
                    },
            } = s
                && *id == len_id
                && lo.kind == ExprKind::Local(start_id)
                && let ExprKind::Local(end_id) = hi.kind
            {
                Some((end_id, i))
            } else {
                None
            }
        })
        .unwrap();
    assert!(!f.locals[end_id].mutable);
    assert!(statements[..subpos].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value} if *id==end_id&&value.kind==ExprKind::Local(2))));
    assert!(statements[..subpos].iter().any(|s| {
        let Statement::Check{kind:CheckKind::Bounds,predicate,..}=s else{return false};
        let ExprKind::Binary(BinOp::And,ordered,bounded)=&predicate.kind else{return false};
        matches!(&ordered.kind,ExprKind::Binary(BinOp::Le,lo,hi) if lo.kind==ExprKind::Local(start_id)&&hi.kind==ExprKind::Local(end_id))
            && matches!(&bounded.kind,ExprKind::Binary(BinOp::Le,hi,right)
                if hi.kind==ExprKind::Local(end_id)&&matches!(&right.kind,ExprKind::Len(base)
                    if matches!(&base.kind,ExprKind::Deref(reference) if reference.kind==ExprKind::Local(*parent))))
    }));
    assert!(
        f.locals
            .iter()
            .enumerate()
            .all(|(id, l)| id == *parent || !matches!(l.ty, Ty::Ref { .. } | Ty::Slice(..)))
    );
    let bytes = encode_program(&p).unwrap();
    assert_eq!(&bytes[..10], b"RABLEMIR\x02\x00");
    assert_eq!(decode_program(&bytes).unwrap(), p);
}
#[test]
fn shared_alias_and_nested_window_forwarding_preserve_origin() {
    let src = format!(
        "{SIZE} #[total] fn pair(a:&[i64],b:&[i64])->u64{{return (*a).len()+(*b).len();}} #[total] fn middle(r:&[i64])->u64{{return pair(&(*r)[0..0],r);}} #[total] fn outer(r:&[i64],lo:u64,hi:u64)->u64{{return middle(&(*r)[lo..hi]);}}"
    );
    let p = lower_src(&src).unwrap();
    let mid = p.functions.iter().find(|f| f.name == "middle").unwrap();
    assert!(
        mid.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s,
                Statement::Call{function,args,..} if function=="pair"
                    && matches!(args[0].kind,ExprKind::BorrowSharedSubslice{parent:0,..})
                    && args[1].kind==ExprKind::Local(0)
            ))
    );
    let out = p.functions.iter().find(|f| f.name == "outer").unwrap();
    assert!(
        out.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s,
                Statement::Call{function,args,..} if function=="middle"
                    && matches!(args[0].kind,ExprKind::BorrowSharedSubslice{parent:0,..})
            ))
    );
}
#[test]
fn endpoint_capture_precedes_later_endpoint_call() {
    let src = format!(
        "{SIZE} #[total] fn bump(x:&mut u64)->u64 {{*x=2;return 3;}} #[total] fn window(r:&[i64])->u64{{let mut lo:u64=1;return size(&(*r)[lo..bump(&mut lo)]);}}"
    );
    let p = lower_src(&src).unwrap();
    let f = p.functions.iter().find(|f| f.name == "window").unwrap();
    let st = &f.blocks[0].statements;
    let lo = f.locals.iter().position(|l| l.name == "lo").unwrap();
    let bump = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="bump"))
        .unwrap();
    let size = st
        .iter()
        .find_map(|s| match s {
            Statement::Call { function, args, .. } if function == "size" => Some(args),
            _ => None,
        })
        .unwrap();
    let ExprKind::BorrowSharedSubslice { start, .. } = &size[0].kind else {
        panic!()
    };
    let ExprKind::Local(id) = start.kind else {
        panic!()
    };
    assert!(st[..bump].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(dest),value} if *dest==id&&value.kind==ExprKind::Local(lo))));
}
#[test]
fn reject_unsupported_parent_child_escape_and_index_types() {
    for s in [
        format!("{SIZE} #[total] fn f(r:&mut [i64])->u64{{return size(&(*r)[0..1]);}}"),
        format!("{SIZE} #[total] fn f(r:&[i64;2])->u64{{return size(&(*r)[0..1]);}}"),
        format!("{SIZE} #[total] fn f(r:&i64)->u64{{return size(&(*r)[0..1]);}}"),
        format!("{SIZE} #[total] fn f(r:&[i64])->u64{{return size(&mut (*r)[0..1]);}}"),
        "#[total] fn set(r:&mut [i64])->u64{return (*r).len();} #[total] fn f(r:&[i64])->u64{return set(&mut (*r)[0..1]);}".into(),
        format!("{SIZE} #[total] fn f(r:&[u8])->u64{{return size(&(*r)[0..1]);}}"),
        format!("{SIZE} #[total] fn f(r:&[i64],lo:i64)->u64{{return size(&(*r)[lo..1]);}}"),
        format!("{SIZE} #[total] fn f(r:&[i64])->u64{{let q=&(*r)[0..1];return size(q);}}"),
        "#[total] fn f(r:&[i64])->&[i64]{return &(*r)[0..1];}".into(),
        format!("{SIZE} fn main()->u64{{let a:[i64;2]=[1,2];let s=&a[0..2];return size(&s[0..1]);}}"),
    ] {
        assert!(lower_src(&s).is_err(),"unexpectedly lowered {s}");
    }
}
#[test]
fn structural_lowering_does_not_claim_dynamic_bounds_or_nonempty_proof() {
    // All these expressions have a valid typed shape; the independent
    // proof must reject out-of-parent and false callee preconditions.
    for range in ["0..0", "3..1", "0..18446744073709551615"] {
        lower_src(&format!(
            "{FIRST} #[total] fn f(r:&[i64])->i64{{return first(&(*r)[{range}]);}}"
        ))
        .unwrap();
    }
}

use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src)?)
}
const SET: &str = "#[total] fn set(r:&mut [i64],x:i64) requires {0<(*r).len()} ensures {(*r)[0]==x} {(*r)[0]=x;return;}";
const WINDOW: &str = "#[total] fn window(r:&mut [i64],lo:u64,hi:u64,x:i64) requires {lo<hi && hi<=(*r).len()} ensures {(*r)[lo]==x} {set(&mut (*r)[lo..hi],x);return;}";

#[test]
fn exclusive_subslice_captures_relative_coordinates_and_preserves_parent_binding() {
    let source = format!(
        "{SET} {WINDOW} fn main()->i64{{let mut a:[i64;4]=[10,20,30,40];window(&mut a[1..4],1,2,99);return a[2];}}"
    );
    let p = lower_src(&source).unwrap();
    let f = p.functions.iter().find(|f| f.name == "window").unwrap();
    let statements = &f.blocks[0].statements;
    let (call, args) = statements
        .iter()
        .enumerate()
        .find_map(|(i, s)| match s {
            Statement::Call { function, args, .. } if function == "set" => Some((i, args)),
            _ => None,
        })
        .unwrap();
    let ExprKind::BorrowExclusiveSubslice { parent, start, len } = &args[0].kind else {
        panic!()
    };
    assert_eq!(*parent, 0);
    assert_eq!(args[0].ty, f.locals[*parent].ty);
    assert_eq!(args[0].ty.borrowed_slice(), Some((&Ty::I64, true)));
    let ExprKind::Local(start_id) = start.kind else {
        panic!()
    };
    let ExprKind::Local(len_id) = len.kind else {
        panic!()
    };
    assert!(!f.locals[start_id].mutable && !f.locals[len_id].mutable);
    assert_eq!(start.ty, Ty::U64);
    assert_eq!(len.ty, Ty::U64);
    assert!(statements[..call].iter().any(|st| matches!(st, Statement::Assign{place:Place::Local(id),value} if *id==start_id&&value.kind==ExprKind::Local(1))));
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
    assert!(statements[..subpos].iter().any(|st| matches!(st,Statement::Assign{place:Place::Local(id),value} if *id==end_id&&value.kind==ExprKind::Local(2))));
    assert!(statements[..subpos].iter().any(|st| {
        let Statement::Check{kind:CheckKind::Bounds,predicate,..}=st else {return false};
        let ExprKind::Binary(BinOp::And,ordered,bounded)=&predicate.kind else {return false};
        matches!(&ordered.kind,ExprKind::Binary(BinOp::Le,lo,hi) if lo.kind==ExprKind::Local(start_id)&&hi.kind==ExprKind::Local(end_id))
          && matches!(&bounded.kind,ExprKind::Binary(BinOp::Le,hi,right) if hi.kind==ExprKind::Local(end_id)
            && matches!(&right.kind,ExprKind::Len(base) if matches!(&base.kind,ExprKind::Deref(reference) if reference.kind==ExprKind::Local(*parent))))
    }));
    assert!(
        f.locals
            .iter()
            .enumerate()
            .all(|(id, l)| id == *parent || !matches!(l.ty, Ty::Ref { .. } | Ty::Slice(..)))
    );
    let bytes = encode_program(&p).unwrap();
    assert_eq!(&bytes[..10], b"RABLEMIR\x03\x00");
    assert_eq!(decode_program(&bytes).unwrap(), p);
}
#[test]
fn endpoint_effect_before_child_and_parent_available_after_call() {
    let source = format!(
        "{SET} #[total] fn bump(r:&mut [i64])->u64 {{(*r)[0]=9;return 3;}} #[total] fn f(r:&mut [i64],lo:u64)->i64{{set(&mut (*r)[lo..bump(r)],4);return (*r)[0];}}"
    );
    let p = lower_src(&source).unwrap();
    let f = p.functions.iter().find(|f| f.name == "f").unwrap();
    let st = &f.blocks[0].statements;
    let bump = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="bump"))
        .unwrap();
    let args = st
        .iter()
        .find_map(|s| match s {
            Statement::Call { function, args, .. } if function == "set" => Some(args),
            _ => None,
        })
        .unwrap();
    let ExprKind::BorrowExclusiveSubslice { start, .. } = &args[0].kind else {
        panic!()
    };
    let ExprKind::Local(id) = start.kind else {
        panic!()
    };
    assert!(st[..bump].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(dest), value} if *dest==id&&value.kind==ExprKind::Local(1))));
}
#[test]
fn whole_parent_suspension_even_empty_and_apparently_disjoint() {
    let pair = "#[total] fn pair(a:&mut [i64],b:&mut [i64]){return;}";
    let first = "#[total] fn first(x:i64,a:&mut [i64]){return;}";
    let later = "#[total] fn later(a:&mut [i64],x:i64){return;}";
    for bad in [
        format!(
            "{pair} #[total] fn f(r:&mut [i64]){{pair(&mut (*r)[0..0],&mut (*r)[0..0]);return;}}"
        ),
        format!(
            "{pair} #[total] fn f(r:&mut [i64]){{pair(&mut (*r)[0..1],&mut (*r)[1..2]);return;}}"
        ),
        format!("{pair} #[total] fn f(r:&mut [i64]){{pair(&mut (*r)[0..1],r);return;}}"),
        format!("{pair} #[total] fn f(r:&mut [i64]){{pair(r,&mut (*r)[0..1]);return;}}"),
        format!("{later} #[total] fn f(r:&mut [i64]){{later(&mut (*r)[0..0],(*r)[0]);return;}}"),
    ] {
        let d = lower_src(&bad).unwrap_err();
        assert!(
            d.iter().any(|d| d.message.contains("reservation")),
            "{bad}: {d:?}"
        );
    }
    for good in [
        format!("{first} #[total] fn f(r:&mut [i64]){{first((*r)[0],&mut (*r)[0..0]);return;}}"),
        format!(
            "{pair} #[total] fn f(r:&mut [i64],q:&mut [i64]){{pair(&mut (*r)[0..0],&mut (*q)[0..0]);return;}}"
        ),
        format!(
            "{SET} #[total] fn f(r:&mut [i64]){{set(&mut (*r)[0..1],9);set(&mut (*r)[1..2],8);return;}}"
        ),
    ] {
        lower_src(&good).unwrap();
    }
}
#[test]
fn reject_mode_type_escape_and_unsupported_source_forms() {
    for s in [
        format!("{SET} #[total] fn f(r:&[i64]){{set(&mut (*r)[0..1],9);return;}}"),
        format!("{SET} #[total] fn f(r:&mut [i64;2]){{set(&mut (*r)[0..1],9);return;}}"),
        format!("{SET} #[total] fn f(r:&mut i64){{set(&mut (*r)[0..1],9);return;}}"),
        format!("{SET} #[total] fn f(r:&mut [u8]){{set(&mut (*r)[0..1],9);return;}}"),
        format!("{SET} #[total] fn f(r:&mut [i64],lo:i64){{set(&mut (*r)[lo..1],9);return;}}"),
        format!("{SET} #[total] fn f(r:&mut [i64]){{let q=&mut (*r)[0..1];set(q,9);return;}}"),
        "#[total] fn f(r:&mut [i64])->&mut [i64]{return &mut (*r)[0..1];}".into(),
        "#[total] fn read(r:&[i64])->i64{return (*r)[0];} #[total] fn f(r:&mut [i64])->i64{return read(&(*r)[0..1]);}".into(),
    ] {
        assert!(lower_src(&s).is_err(),"unexpectedly lowered {s}");
    }
}
#[test]
fn dynamic_bounds_are_not_established_by_source_lowering() {
    for range in ["0..0", "3..1", "0..18446744073709551615"] {
        lower_src(&format!(
            "{SET} #[total] fn f(r:&mut [i64]){{set(&mut (*r)[{range}],9);return;}}"
        ))
        .unwrap();
    }
}

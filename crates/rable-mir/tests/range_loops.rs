use rable_mir::*;

fn low(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = low(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "{src}: expected {needle:?}, got {errors:?}"
    );
}
fn as_local(e: &Expr) -> LocalId {
    let ExprKind::Local(id) = e.kind else {
        panic!("expected local: {e:?}")
    };
    id
}
fn binary_parts(e: &Expr, op: BinOp) -> (&Expr, &Expr) {
    let ExprKind::Binary(actual, left, right) = &e.kind else {
        panic!("expected binary: {e:?}")
    };
    assert_eq!(*actual, op);
    (left, right)
}
fn header(f: &Function) -> (BlockId, &BasicBlock) {
    f.blocks
        .iter()
        .enumerate()
        .find(|(_, b)| b.decreases.is_some())
        .expect("range header")
}

#[test]
fn explicit_ordered_range_cutpoint_proves_generated_bounds_and_measure() {
    let p = low(r#"
      #[total] fn fill(n:u64)->[u8;4] requires{n<=4}
        ensures{forall k:u64 in 0..n {result[k]==1}}
      {
        let mut a:[u8;4]=[0,0,0,0];
        for i:u64 in 0..n invariant{forall k:u64 in 0..i {a[k]==1}} {
          a[i]=1;
        }
        return a;
      }
    "#)
    .unwrap();
    let f = &p.functions[0];
    let (h, b) = header(f);
    let initial = &f.blocks[f.entry];
    let Terminator::Branch {
        condition,
        then_block,
        else_block,
    } = &initial.terminator
    else {
        panic!()
    };
    assert_eq!(*then_block, h);
    let exit = *else_block;
    let (start, end) = binary_parts(condition, BinOp::Le);
    let (start_id, end_id) = (as_local(start), as_local(end));
    assert_ne!(start_id, end_id);
    assert!(!f.locals[start_id].mutable);
    assert!(!f.locals[end_id].mutable);

    let (first, idx) = binary_parts(&b.invariants[0], BinOp::Le);
    assert_eq!(as_local(first), start_id);
    let index = as_local(idx);
    assert!(f.locals[index].mutable);
    assert!(f.locals[index].name.starts_with("$range"));
    let (idx, last) = binary_parts(&b.invariants[1], BinOp::Le);
    assert_eq!(as_local(idx), index);
    assert_eq!(as_local(last), end_id);
    assert!(matches!(b.invariants[2].kind, ExprKind::Quantifier { .. }));
    let (last, idx) = binary_parts(b.decreases.as_ref().unwrap(), BinOp::Sub);
    assert_eq!(as_local(last), end_id);
    assert_eq!(as_local(idx), index);
    let Terminator::Branch {
        condition,
        then_block,
        else_block,
    } = &b.terminator
    else {
        panic!()
    };
    assert_eq!(*else_block, exit);
    let (idx, last) = binary_parts(condition, BinOp::Lt);
    assert_eq!(as_local(idx), index);
    assert_eq!(as_local(last), end_id);

    let body = &f.blocks[*then_block];
    assert_eq!(body.terminator, Terminator::Goto(h));
    assert!(body.statements.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Bounds,
            ..
        }
    )));
    let check=body.statements.iter().position(|s|matches!(s,
        Statement::Check{kind:CheckKind::Overflow,predicate:Expr{kind:ExprKind::Fits{ty:Ty::U64,value},..},..}
        if matches!(&value.kind,ExprKind::Binary(BinOp::Add,left,right) if left.kind==ExprKind::Local(index)&&right.kind==ExprKind::Int(1)))).unwrap();
    assert!(
        body.statements[check + 1..]
            .iter()
            .any(|s| matches!(s,Statement::Assign{place:Place::Local(id),..} if *id==index))
    );
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}
#[test]
fn endpoints_evaluated_once_in_order_and_snapshotted_before_binder_scope() {
    let p = low(r#"
      #[total] fn left(r:&mut[u64;1])->u64{(*r)[0]=1;return 0;}
      #[total] fn right(r:&mut[u64;1])->u64{(*r)[0]=2;return 2;}
      #[total] fn f()->u64{
        let mut a:[u64;1]=[0];
        for i:u64 in left(&mut a)..right(&mut a) {assert(i<2);}
        return a[0];
      }
    "#)
    .unwrap();
    let f = &p.functions[2];
    let bb = &f.blocks[f.entry];
    let calls = bb
        .statements
        .iter()
        .enumerate()
        .filter_map(|(pos, s)| match s {
            Statement::Call { function, dest, .. } => Some((pos, function.as_str(), *dest)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        calls.iter().map(|(_, n, _)| *n).collect::<Vec<_>>(),
        ["left", "right"]
    );
    let Terminator::Branch { condition, .. } = &bb.terminator else {
        panic!()
    };
    let (a, b) = binary_parts(condition, BinOp::Le);
    let snapshot_a = as_local(a);
    let snapshot_b = as_local(b);
    assert!(bb.statements[calls[0].0+1..calls[1].0].iter().any(|s|matches!(
        s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(src),..}} if *id==snapshot_a&&*src==calls[0].2)));
    assert!(bb.statements[calls[1].0+1..].iter().any(|s|matches!(
        s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(src),..}} if *id==snapshot_b&&*src==calls[1].2)));
    assert_eq!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter(|s| matches!(s, Statement::Call { .. }))
            .count(),
        2
    );
}
#[test]
fn reversed_and_equal_ranges_have_explicit_distinct_entry_semantics() {
    for s in [
        "#[total] fn f(){for i:u64 in 2..1 invariant{false}{}}",
        "#[total] fn f(){for i:u64 in 2..2 invariant{false}{}}",
    ] {
        let p = low(s).unwrap();
        let f = &p.functions[0];
        let (h, b) = header(f);
        assert!(matches!(b.invariants[2].kind, ExprKind::Bool(false)));
        let Terminator::Branch {
            condition,
            then_block,
            else_block,
        } = &f.blocks[f.entry].terminator
        else {
            panic!()
        };
        // The user invariant remains at the only ordered-range header.
        // Reversed input never enters it; equal input enters it then exits.
        assert_eq!(*then_block, h);
        let _ = binary_parts(condition, BinOp::Le);
        let Terminator::Branch {
            condition,
            else_block: header_exit,
            ..
        } = &b.terminator
        else {
            panic!()
        };
        let _ = binary_parts(condition, BinOp::Lt);
        assert_eq!(*else_block, *header_exit);
    }
}
#[test]
fn max_u64_successor_checked_and_return_has_no_generated_increment() {
    let p=low("#[total] fn f()->u64{let mut n:u64=0; for i:u64 in 18446744073709551614..18446744073709551615 invariant{n<=1}{n=n+1;}return n;}").unwrap();
    let f = &p.functions[0];
    let (_, b) = header(f);
    let Terminator::Branch { then_block, .. } = &b.terminator else {
        panic!()
    };
    assert!(f.blocks[*then_block].statements.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Overflow,
            ..
        }
    )));
    let p = low("#[total] fn f(a:u64,b:u64)->u64{for i:u64 in a..b {return i;}return 0;}").unwrap();
    let f = &p.functions[0];
    let (_, b) = header(f);
    let Terminator::Branch {
        then_block,
        else_block,
        ..
    } = &b.terminator
    else {
        panic!()
    };
    assert!(matches!(
        f.blocks[*then_block].terminator,
        Terminator::Return(_)
    ));
    assert!(matches!(
        f.blocks[*else_block].terminator,
        Terminator::Return(_)
    ));
    assert!(!f.blocks[*then_block].statements.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Overflow,
            ..
        }
    )));
}
#[test]
fn scope_exact_induction_type_and_immutability() {
    for (s, n) in [
        ("fn f(){for i:i64 in 0..1 {}}", "exactly u64"),
        ("fn f(){for i:u32 in 0..1 {}}", "exactly u64"),
        ("fn f(a:i64){for i:u64 in a..1 {}}", "expected U64"),
        ("fn f(){for i:u64 in i..1 {}}", "unknown local"),
        (
            "fn f(){for i:u64 in 0..1 {i=0;}}",
            "immutable range loop binding",
        ),
        (
            "fn f(){for i:u64 in 0..1 {let r=&mut i;}}",
            "immutable range loop binding",
        ),
        (
            "fn f(){for i:u64 in 0..1 {let i:u64=0;}}",
            "duplicate local",
        ),
        (
            "fn f()->u64{for i:u64 in 0..1 {} return i;}",
            "unknown local",
        ),
        ("fn f(){for i:u64 in 0..1 {break;}}", "unknown local"),
        ("fn f(){for i:u64 in 0..1 {continue;}}", "unknown local"),
        (
            "#[total] fn c()->bool{return true;} fn f(){for i:u64 in 0..1 invariant{c()} {}}",
            "calls are not supported in pure specifications",
        ),
        (
            "#[total] fn f<T>(x:T){for i:u64 in 0..1 {let i:u64=1;}}",
            "duplicate local",
        ),
    ] {
        fail(s, n);
    }
    low("fn f()->u64{let i:u64=1;for i:u64 in i..2 {if true{let mut i:u64=0;i=1;}let r=&i;assert(*r==i);}return i;}").unwrap();
}
#[test]
fn module_and_constant_scope_nested_ranges_and_generic_substitution() {
    let root = ModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_module(
            r#"
      mod types;
      use crate::types::CAP as i;
      #[total] fn f<T>(x:T)->u64 {
        let mut n:u64=0;
        for i:u64 in i..4 invariant{n<=2} {
          for j:u64 in i..i {assert(j==i);}
          n=n+1;
        }
        return n;
      }
      fn main()->u64{return f::<u8>(0);}
    "#,
        )
        .unwrap(),
    };
    let child = ModuleUnit {
        path: vec!["types".into()],
        offset: 1000,
        file: rable_syntax::parse_module("pub const CAP:u64=2;").unwrap(),
    };
    let flat = resolve_modules(&[root, child]).unwrap();
    let p = lower(&flat).unwrap();
    let helper = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    assert_eq!(
        helper
            .blocks
            .iter()
            .filter(|b| b.decreases.is_some())
            .count(),
        2
    );
    assert!(helper.blocks[0].statements.iter().any(|s| matches!(
        s,
        Statement::Assign {
            value: Expr {
                ty: Ty::U64,
                kind: ExprKind::Int(2)
            },
            ..
        }
    )));
}

use rable_mir::*;
use rable_syntax as ast;

fn e(kind: ast::ExprKind) -> ast::Expr {
    ast::Expr {
        kind,
        span: Span::default(),
    }
}
fn var(name: &str) -> ast::Expr {
    e(ast::ExprKind::Var(name.into()))
}
fn num(n: i128) -> ast::Expr {
    e(ast::ExprKind::Int(n))
}
fn bin(op: BinOp, l: ast::Expr, r: ast::Expr) -> ast::Expr {
    e(ast::ExprKind::Binary(op, Box::new(l), Box::new(r)))
}
fn unary(op: UnOp, x: ast::Expr) -> ast::Expr {
    e(ast::ExprKind::Unary(op, Box::new(x)))
}
fn lower_return(source: &str, expr: ast::Expr) -> Result<Program, Vec<Diagnostic>> {
    let mut p = ast::parse(source).expect("fixture parses");
    let last = p.functions.last_mut().unwrap().body.last_mut().unwrap();
    last.kind = ast::StmtKind::Return(Some(expr));
    lower(&p)
}
fn fail(source: &str, expr: ast::Expr, needle: &str) {
    let d = lower_return(source, expr).unwrap_err();
    assert!(
        d.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {d:?} in {source}"
    );
}

#[test]
fn same_type_bitwise_and_complement_all_eight_widths_are_not_arithmetic() {
    for (spelling, ty, width) in [
        ("i8", Ty::I8, 8),
        ("u8", Ty::U8, 8),
        ("i16", Ty::I16, 16),
        ("u16", Ty::U16, 16),
        ("i32", Ty::I32, 32),
        ("u32", Ty::U32, 32),
        ("i64", Ty::I64, 64),
        ("u64", Ty::U64, 64),
    ] {
        assert_eq!(ty.integer_width(), Some(width));
        let src = format!("fn f(x:{spelling},y:{spelling})->{spelling}{{return x;}}");
        for op in [BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor] {
            let p = lower_return(&src, bin(op, var("x"), var("y"))).unwrap();
            let f = &p.functions[0];
            let st = &f.blocks[0].statements;
            assert_eq!(f.ret, ty);
            assert!(!st.iter().any(|s| matches!(s, Statement::Check { .. })));
            assert!(
                matches!(&st[0],Statement::Assign{value:Expr{ty:out,kind:ExprKind::Binary(found,l,r)},..} if *found==op&&out==&ty&&l.ty==ty&&r.ty==ty)
            );
        }
        let p = lower_return(&src, unary(UnOp::BitNot, var("x"))).unwrap();
        let st = &p.functions[0].blocks[0].statements;
        assert!(
            matches!(&st[0],Statement::Assign{value:Expr{ty:out,kind:ExprKind::Unary(UnOp::BitNot,x)},..} if out==&ty&&x.ty==ty)
        );
        assert!(!st.iter().any(|s| matches!(s, Statement::Check { .. })));
    }
    for t in [
        Ty::Bool,
        Ty::Unit,
        Ty::Array(Box::new(Ty::I64), 1),
        Ty::Slice(Box::new(Ty::I64)),
    ] {
        assert_eq!(t.integer_width(), None);
    }
}
#[test]
fn shift_count_guard_exact_width_u64_and_materialized_result() {
    for (spelling, ty, width) in [
        ("i8", Ty::I8, 8),
        ("u8", Ty::U8, 8),
        ("i16", Ty::I16, 16),
        ("u16", Ty::U16, 16),
        ("i32", Ty::I32, 32),
        ("u32", Ty::U32, 32),
        ("i64", Ty::I64, 64),
        ("u64", Ty::U64, 64),
    ] {
        let src = format!("fn f(x:{spelling},count:u64)->{spelling}{{return x;}}");
        for (op, count) in [
            (BinOp::Shl, var("count")),
            (BinOp::Shr, var("count")),
            (BinOp::Shl, num(0)),
            (BinOp::Shr, num(width - 1)),
            // Invalid counts survive typed lowering only as explicit false
            // proof obligations. They must never be treated as masked counts.
            (BinOp::Shl, num(width)),
            (BinOp::Shr, num(u64::MAX as i128)),
        ] {
            let p = lower_return(&src, bin(op, var("x"), count)).unwrap();
            let st = &p.functions[0].blocks[0].statements;
            let [
                Statement::Check {
                    kind: CheckKind::Shift,
                    predicate,
                    ..
                },
                Statement::Assign { value, .. },
            ] = st.as_slice()
            else {
                panic!("{st:?}")
            };
            let ExprKind::Binary(BinOp::Lt, guard_count, guard_limit) = &predicate.kind else {
                panic!()
            };
            assert_eq!(guard_count.ty, Ty::U64);
            assert_eq!(guard_limit.ty, Ty::U64);
            assert_eq!(guard_limit.kind, ExprKind::Int(width));
            let ExprKind::Binary(found, left, right) = &value.kind else {
                panic!()
            };
            assert_eq!(*found, op);
            assert_eq!(&right.kind, &guard_count.kind);
            assert_eq!(left.ty, ty);
            assert_eq!(right.ty, Ty::U64);
            assert_eq!(value.ty, ty);
        }
    }
}
#[test]
fn rejects_boolean_aggregate_mixed_width_and_signed_counts_without_conversion() {
    fail(
        "fn f(x:bool,y:bool)->bool{return x;}",
        bin(BinOp::BitAnd, var("x"), var("y")),
        "requires a fixed-width integer",
    );
    fail(
        "fn f(x:bool)->bool{return x;}",
        unary(UnOp::BitNot, var("x")),
        "requires a fixed-width integer",
    );
    fail(
        "fn f(x:i8,y:u8)->i8{return x;}",
        bin(BinOp::BitOr, var("x"), var("y")),
        "expected I8",
    );
    fail(
        "fn f(x:u8,y:u16)->u8{return x;}",
        bin(BinOp::BitXor, var("x"), var("y")),
        "expected U8",
    );
    fail(
        "fn f(x:u8,count:u8)->u8{return x;}",
        bin(BinOp::Shl, var("x"), var("count")),
        "expected U64",
    );
    fail(
        "fn f(x:i64,count:i64)->i64{return x;}",
        bin(BinOp::Shr, var("x"), var("count")),
        "expected U64",
    );
    fail(
        "fn f(x:i64)->i64{return x;}",
        bin(BinOp::Shl, var("x"), unary(UnOp::Neg, num(1))),
        "negation requires a signed integer",
    );
    fail(
        "fn f(x:i64)->i64{return x;}",
        bin(BinOp::Shr, var("x"), num(-1)),
        "cannot be represented as U64",
    );
    fail(
        "fn f(x:u8)->u8{return x;}",
        bin(BinOp::BitAnd, var("x"), num(256)),
        "cannot be represented as U8",
    );
    fail(
        "fn f(x:[u8;2])->u8{return 0;}",
        bin(BinOp::BitXor, var("x"), num(0)),
        "expected U8",
    );
    fail(
        "struct S{x:i8} fn f(a:S)->i8{return 0;}",
        unary(UnOp::BitNot, var("a")),
        "expected I8",
    );
    fail(
        "enum E{A} fn f(a:E)->i8{return 0;}",
        bin(BinOp::BitOr, var("a"), num(0)),
        "expected I8",
    );
}
#[test]
fn shift_count_type_never_infers_left_width_and_literals_are_contextual() {
    let mut p = ast::parse("fn f(count:u64)->i64{let x=1;return x;}").unwrap();
    let ast::StmtKind::Let { value, .. } = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    *value = bin(BinOp::Shl, num(1), var("count"));
    let p = lower(&p).unwrap();
    assert_eq!(
        p.functions[0]
            .locals
            .iter()
            .find(|l| l.name == "x")
            .unwrap()
            .ty,
        Ty::I64
    );
    let p = lower_return(
        "fn f(count:u64)->u8{return 0;}",
        bin(BinOp::Shl, num(1), var("count")),
    )
    .unwrap();
    assert_eq!(p.functions[0].ret, Ty::U8);
    let p = lower_return(
        "fn f(x:i16)->bool{return true;}",
        bin(BinOp::Eq, bin(BinOp::BitAnd, num(7), var("x")), num(0)),
    )
    .unwrap();
    assert!(p.functions[0].blocks[0].statements.iter().any(|s| matches!(
        s,
        Statement::Assign {
            value: Expr {
                ty: Ty::I16,
                kind: ExprKind::Binary(BinOp::BitAnd, ..)
            },
            ..
        }
    )));
}
#[test]
fn specifications_keep_finite_word_terms_and_unbounded_math_inputs_for_proof() {
    let mut p = ast::parse("#[total] fn f(x:i8,count:u64)->i8 ensures{true}{return x;}").unwrap();
    let old = e(ast::ExprKind::Old(Box::new(var("x"))));
    p.functions[0].ensures[0] = bin(
        BinOp::Eq,
        e(ast::ExprKind::Result),
        unary(
            UnOp::BitNot,
            bin(
                BinOp::Shr,
                bin(BinOp::Add, old, num(1)),
                bin(BinOp::Sub, var("count"), num(1)),
            ),
        ),
    );
    let p = lower(&p).unwrap();
    let f = &p.functions[0];
    assert!(f.blocks[0].statements.is_empty()); // no execution checks in contracts
    let ExprKind::Binary(BinOp::Eq, _, right) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Unary(UnOp::BitNot, shift) = &right.kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Shr, left, count) = &shift.kind else {
        panic!()
    };
    assert_eq!(shift.ty, Ty::I8);
    assert_eq!(left.ty, Ty::I8);
    assert_eq!(count.ty, Ty::U64);
    assert!(matches!(&left.kind,ExprKind::Binary(BinOp::Add,l,_) if l.kind==ExprKind::Old(0)));
    assert!(matches!(&count.kind, ExprKind::Binary(BinOp::Sub, ..)));
}
#[test]
fn bitwise_left_snapshot_precedes_effectful_right_and_ordinary_add_still_checked() {
    let src = "#[total] fn mutate(a:&mut [i64;2])->i64{(*a)[0]=9;return 7;} fn main()->i64{let mut a:[i64;2]=[1,2];return 0;}";
    let left = e(ast::ExprKind::Index(Box::new(var("a")), Box::new(num(0))));
    let right = e(ast::ExprKind::Call(
        "mutate".into(),
        vec![e(ast::ExprKind::Borrow {
            mutable: true,
            expr: Box::new(var("a")),
        })],
    ));
    let p = lower_return(src, bin(BinOp::BitXor, left, right)).unwrap();
    let f = &p.functions[1];
    let st = &f.blocks[0].statements;
    let call = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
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
    assert!(st[call+1..].iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Binary(BinOp::BitXor,left,_),..},..} if left.kind==ExprKind::Local(snapshot))));
    let p = lower_return(
        "fn f(x:u8,count:u64)->u8{return x;}",
        bin(BinOp::Add, bin(BinOp::Shl, var("x"), var("count")), num(1)),
    )
    .unwrap();
    let checks = p.functions[0].blocks[0]
        .statements
        .iter()
        .filter_map(|s| match s {
            Statement::Check { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(checks, [CheckKind::Shift, CheckKind::Overflow]);
}

fn lower_source(source: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&ast::parse(source).expect("bitwise source parses"))
}
#[test]
fn parsed_precedence_preserves_operator_order_and_shift_guard() {
    let p =
        lower_source("fn blend(x:u8,y:u8,z:u8,n:u64)->u8{return x | y ^ z & x << n + 1;}").unwrap();
    let st = &p.functions[0].blocks[0].statements;
    let ops = st
        .iter()
        .filter_map(|s| match s {
            Statement::Assign {
                value:
                    Expr {
                        kind: ExprKind::Binary(op, ..),
                        ..
                    },
                ..
            } => Some(*op),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        ops,
        [
            BinOp::Add,
            BinOp::Shl,
            BinOp::BitAnd,
            BinOp::BitXor,
            BinOp::BitOr
        ]
    );
    let checks = st
        .iter()
        .filter_map(|s| match s {
            Statement::Check { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(checks, [CheckKind::Overflow, CheckKind::Shift]);
    let p = lower_source("fn f(x:u8,y:u8)->bool{return x & 1 == 0 && y >> 1 == 0;}").unwrap();
    let f = &p.functions[0];
    assert!(matches!(f.blocks[0].terminator, Terminator::Branch { .. }));
    assert!(
        f.blocks
            .iter()
            .skip(1)
            .flat_map(|b| &b.statements)
            .any(|s| matches!(
                s,
                Statement::Check {
                    kind: CheckKind::Shift,
                    ..
                }
            ))
    );
    assert!(!f.blocks[0].statements.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Shift,
            ..
        }
    )));
}
#[test]
fn parsed_contextual_complement_and_generic_closers() {
    let p=lower_source("#[total] fn clean(word:u8)->u8 ensures{result & ~64 == old(word) & ~96}{return word & ~32;}").unwrap();
    let f = &p.functions[0];
    assert!(f.blocks[0].statements.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Unary(UnOp::BitNot,x),ty:Ty::U8},..} if x.ty==Ty::U8&&x.kind==ExprKind::Int(32))));
    let ExprKind::Binary(BinOp::Eq, left, right) = &f.ensures[0].kind else {
        panic!()
    };
    for side in [left, right] {
        assert!(
            matches!(&side.kind,ExprKind::Binary(BinOp::BitAnd,_,r) if matches!(&r.kind,ExprKind::Unary(UnOp::BitNot,operand) if operand.ty==Ty::U8))
        );
    }
    let p =
        lower_source("#[total] fn id<T>(x:T)->T{return x;} fn f(x:u8)->u8{return id::<u8>(x)<<2;}")
            .unwrap();
    let f = &p.functions[0];
    assert!(f.blocks[0].statements.iter().any(
        |s| matches!(s,Statement::Call{function,..} if function.starts_with("__rable_mono_fn_"))
    ));
    assert!(f.blocks[0].statements.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Shift,
            ..
        }
    )));
    // Adjacent generic closers are parsed as type delimiters, and the
    // existing scalar-only generic specialization policy rejects nested
    // nominal arguments during lowering, not syntax parsing.
    let parsed = ast::parse("struct Wrap<T>{x:T} fn f(v:Wrap<Wrap<i64>>){}").unwrap();
    let errors = lower(&parsed).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|d| d.message.contains("concrete scalar integer or bool"))
    );
}
#[test]
fn parsed_type_error_and_nonadjacent_angle_rejections() {
    for (source, needle) in [
        ("fn f(a:u8,b:u16)->u8{return a&b;}", "expected U8"),
        ("fn f(a:i8,b:i64)->i8{return a>>b;}", "expected U64"),
        (
            "fn f(a:i8)->i8{return a<<-1;}",
            "negation requires a signed integer",
        ),
        ("fn f(a:bool)->bool{return ~a;}", "fixed-width integer"),
        (
            "fn f(a:bool,b:bool)->bool{return a|b;}",
            "fixed-width integer",
        ),
        (
            "fn f(a:u8)->u8{return a&256;}",
            "cannot be represented as U8",
        ),
    ] {
        let errors = lower_source(source).unwrap_err();
        assert!(
            errors.iter().any(|d| d.message.contains(needle)),
            "{source}: {errors:?}"
        );
    }
    for source in [
        "fn f(a:u8)->u8{return a > > 1;}",
        "fn f(a:u8)->u8{return a < < 1;}",
        "fn f(a:u8)->u8{return a >/* gap */> 1;}",
    ] {
        assert!(ast::parse(source).is_err(), "{source}");
    }
}

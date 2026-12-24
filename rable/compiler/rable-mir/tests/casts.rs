use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn f(src: &str) -> Function {
    lower_src(src).unwrap().functions.remove(0)
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn every_integer_width_pair_emits_exact_cross_type_guard() {
    let widths = [
        ("i8", Ty::I8),
        ("i16", Ty::I16),
        ("i32", Ty::I32),
        ("i64", Ty::I64),
        ("u8", Ty::U8),
        ("u16", Ty::U16),
        ("u32", Ty::U32),
        ("u64", Ty::U64),
    ];
    for (from, src) in &widths {
        for (to, dst) in &widths {
            let fun = f(&format!("fn f(x:{from})->{to}{{return cast::<{to}>(x);}}"));
            let bb = &fun.blocks[0];
            let [
                Statement::Check {
                    id,
                    kind: CheckKind::Overflow,
                    predicate,
                    ..
                },
                Statement::Assign {
                    place: Place::Local(dest),
                    value,
                },
            ] = bb.statements.as_slice()
            else {
                panic!("unexpected cast lowering {bb:?}")
            };
            assert_eq!(*id, 0);
            assert_eq!(predicate.ty, Ty::Bool);
            let ExprKind::Fits { ty, value: operand } = &predicate.kind else {
                panic!()
            };
            assert_eq!(ty, dst);
            assert_eq!(&operand.ty, src);
            assert_eq!(operand.kind, ExprKind::Local(0));
            assert_eq!(&value.ty, dst);
            assert_eq!(value.kind, ExprKind::Cast(operand.clone()));
            assert_eq!(fun.locals[*dest].ty, *dst);
            let Terminator::Return(expr) = &bb.terminator else {
                panic!()
            };
            assert_eq!(expr.kind, ExprKind::Local(*dest));
        }
    }
}
#[test]
fn explicit_cast_does_not_contextually_type_operand() {
    let fun = f("fn f()->u8{return cast::<u8>(255);}");
    let Statement::Check { predicate, .. } = &fun.blocks[0].statements[0] else {
        panic!()
    };
    let ExprKind::Fits { ty, value } = &predicate.kind else {
        panic!()
    };
    assert_eq!(*ty, Ty::U8);
    assert_eq!(value.ty, Ty::I64);
    assert_eq!(value.kind, ExprKind::Int(255));
    fail(
        "fn f()->u64{return cast::<u64>(18446744073709551615);}",
        "cannot be represented as I64",
    );
    f("fn f()->u64{let x:u64=18446744073709551615;return cast::<u64>(x);}");
    // Invalid value conversions remain explicit proof obligations instead of
    // pretending that the literal itself has a target type.
    f("fn f()->u8{return cast::<u8>(-1);}");
    f("fn f()->i8{return cast::<i8>(128);}");
    fail("fn f()->u32{return 1+cast::<u8>(1);}", "expected U32");
    f("fn f()->u8{return 1+cast::<u8>(1);}");
}
#[test]
fn nested_cast_checks_follow_operand_checks_and_evaluation_order() {
    let fun = f("fn f(x:i8,y:i8)->u32{return cast::<u32>(cast::<i16>(x+y));}");
    let guards = fun.blocks[0]
        .statements
        .iter()
        .filter_map(|s| {
            if let Statement::Check {
                predicate:
                    Expr {
                        kind: ExprKind::Fits { ty, value },
                        ..
                    },
                ..
            } = s
            {
                Some((ty, value.ty.clone()))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        guards,
        [(&Ty::I8, Ty::I8), (&Ty::I16, Ty::I8), (&Ty::U32, Ty::I16)]
    );
    assert!(matches!(
        fun.blocks[0].statements[1],
        Statement::Assign {
            value: Expr {
                kind: ExprKind::Binary(BinOp::Add, ..),
                ..
            },
            ..
        }
    ));
    let p =
        lower_src("#[total] fn h(x:i64)->i64{return x;} fn f(x:i64)->u8{return cast::<u8>(h(x));}")
            .unwrap();
    let bb = &p.functions[1].blocks[0];
    let call = bb
        .statements
        .iter()
        .position(|s| matches!(s, Statement::Call { .. }))
        .unwrap();
    assert!(matches!(
        bb.statements[call + 1],
        Statement::Check {
            kind: CheckKind::Overflow,
            ..
        }
    ));
}
#[test]
fn casts_in_contracts_are_partial_math_expressions() {
    let fun = f(
        "fn f(x:i8)->i16 requires {cast::<i16>(x)>=0} ensures {result==cast::<i16>(old(x)+1)} {return 0;}",
    );
    assert!(fun.blocks[0].statements.is_empty());
    let ExprKind::Binary(BinOp::Eq, _, right) = &fun.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Cast(inner) = &right.kind else {
        panic!()
    };
    assert_eq!(right.ty, Ty::I16);
    assert_eq!(inner.ty, Ty::I8);
    assert!(matches!(inner.kind, ExprKind::Binary(BinOp::Add, ..)));
    f(
        "#[total] fn count(mut x:u8)->u8 ensures {forall i:u8 in 0..x {cast::<u64>(i)<256}} {while x>0 invariant {cast::<i64>(x)>=0} decreases {cast::<u64>(x)} {x=x-1;}return x;}",
    );
}
#[test]
fn casts_work_in_arrays_and_index_positions_without_relaxing_index_rule() {
    f("fn f(x:i64)->i8{return [cast::<i8>(x),5][0];}");
    f("fn f(x:u8)->i64{return [1,2][cast::<u64>(x)];}");
    f("fn f(mut a:[i16;2],x:u8){a[cast::<i64>(x)]=cast::<i16>(x);}");
    f("fn f(a:[i16;2])->u32{return cast::<u32>(a.len());}");
    fail(
        "fn f(x:i64)->i64{return [1][cast::<u8>(x)];}",
        "index must be i64 or u64",
    );
    fail("fn f(a:[i16;2])->u32{return a.len();}", "expected U32");
    let p = lower_src(
        "fn main()->bool{return h(cast::<u8>(0));} #[total] fn h(n:u8)->bool{return n==0;}",
    )
    .unwrap();
    assert!(
        p.functions[0].blocks[0]
            .statements
            .iter()
            .any(|s| matches!(s,Statement::Call{args,..} if args[0].ty==Ty::U8))
    );
}
#[test]
fn noninteger_values_and_targets_rejected() {
    fail(
        "fn f()->u8{return cast::<u8>(true);}",
        "cast operand must be an integer",
    );
    fail(
        "fn f()->bool{return cast::<bool>(1);}",
        "cast target must be an integer",
    );
    fail(
        "fn f()->u8{return cast::<u8>([1]);}",
        "cast operand must be an integer",
    );
    fail(
        "#[total] fn f()->[i64;1]{return cast::<[i64;1]>(1);}",
        "cast target must be an integer",
    );
    fail("fn f(){cast::<()>(1);}", "cast target must be an integer");
    fail(
        "fn f()->i8 {let x=1;let r=&x;return cast::<i8>(r);}",
        "not first-class",
    );
    fail("fn f(x:i8)->i16{return x;}", "expected I16");
}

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
fn literal_boundaries_and_default_width() {
    let all = [
        ("i8", Ty::I8),
        ("i16", Ty::I16),
        ("i32", Ty::I32),
        ("i64", Ty::I64),
        ("u8", Ty::U8),
        ("u16", Ty::U16),
        ("u32", Ty::U32),
        ("u64", Ty::U64),
    ];
    for (name, t) in all {
        let (lo, hi) = t.integer_bounds().unwrap();
        for n in [lo, hi] {
            let fun = f(&format!("fn f()->{name} {{return {n};}}"));
            let Terminator::Return(expr) = &fun.blocks[0].terminator else {
                panic!()
            };
            assert_eq!(expr.ty, t);
            assert_eq!(expr.kind, ExprKind::Int(n));
        }
        let src = format!("fn f()->{name} {{return {};}}", lo - 1);
        assert!(lower_src(&src).is_err(), "accepted {src}");
        fail(
            &format!("fn f()->{name} {{return {};}}", hi + 1),
            "cannot be represented",
        );
    }
    let fun = f("fn f()->i64{let x=2;return x;}");
    assert_eq!(fun.locals[0].ty, Ty::I64);
}
#[test]
fn arithmetic_and_negation_emit_target_width_overflow_guard() {
    for (name, t) in [
        ("i8", Ty::I8),
        ("i16", Ty::I16),
        ("i32", Ty::I32),
        ("u8", Ty::U8),
        ("u16", Ty::U16),
        ("u32", Ty::U32),
    ] {
        let fun = f(&format!(
            "fn f(x:{name}, y:{name})->{name}{{return 1+x*y-y;}}"
        ));
        let checks = fun.blocks[0]
            .statements
            .iter()
            .filter_map(|s| {
                if let Statement::Check {
                    kind: CheckKind::Overflow,
                    predicate,
                    ..
                } = s
                {
                    Some(predicate)
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        assert_eq!(checks.len(), 3);
        for p in checks {
            let ExprKind::Fits { ty, value } = &p.kind else {
                panic!()
            };
            assert_eq!(*ty, t);
            assert_eq!(value.ty, t);
        }
        if t.is_signed_integer() {
            let fun = f(&format!("fn f(x:{name})->{name}{{return -x;}}"));
            assert!(
                matches!(&fun.blocks[0].statements[0],Statement::Check{kind:CheckKind::Overflow,predicate:Expr{kind:ExprKind::Fits{ty,..},..},..} if ty==&t)
            );
        } else {
            fail(
                &format!("fn f(x:{name})->{name}{{return -x;}}"),
                "negation requires a signed integer",
            );
        }
    }
}
#[test]
fn division_remainder_check_each_signed_width_and_zero_for_unsigned() {
    for (name, t) in [
        ("i8", Ty::I8),
        ("i16", Ty::I16),
        ("i32", Ty::I32),
        ("i64", Ty::I64),
        ("u8", Ty::U8),
        ("u16", Ty::U16),
        ("u32", Ty::U32),
        ("u64", Ty::U64),
    ] {
        for op in ["/", "%"] {
            let fun = f(&format!(
                "fn f(x:{name},y:{name})->{name}{{return x{op}y;}}"
            ));
            let Statement::Check {
                kind: CheckKind::Division,
                predicate,
                ..
            } = &fun.blocks[0].statements[0]
            else {
                panic!()
            };
            let nonzero = match &predicate.kind {
                ExprKind::Binary(BinOp::And, nz, safe) if t.is_signed_integer() => {
                    let ExprKind::Unary(UnOp::Not, inner) = &safe.kind else {
                        panic!()
                    };
                    let ExprKind::Binary(BinOp::And, min, minusone) = &inner.kind else {
                        panic!()
                    };
                    let ExprKind::Binary(BinOp::Eq, _, lo) = &min.kind else {
                        panic!()
                    };
                    let ExprKind::Binary(BinOp::Eq, _, neg1) = &minusone.kind else {
                        panic!()
                    };
                    assert_eq!(lo.kind, ExprKind::Int(t.integer_bounds().unwrap().0));
                    assert_eq!(lo.ty, t);
                    assert_eq!(neg1.ty, t);
                    assert_eq!(neg1.kind, ExprKind::Int(-1));
                    &**nz
                }
                _ if !t.is_signed_integer() => predicate,
                _ => panic!(),
            };
            let ExprKind::Binary(BinOp::Ne, _, zero) = &nonzero.kind else {
                panic!()
            };
            assert_eq!(zero.kind, ExprKind::Int(0));
            assert_eq!(zero.ty, t);
        }
    }
}
#[test]
fn rejects_mixed_types_and_unsigned_negation() {
    fail("fn f(x:i8,y:i16)->i8{return x+y;}", "expected I8");
    fail("fn f(x:u8,y:i8)->bool{return x<y;}", "expected U8");
    fail("fn f(x:i8)->i16{return x;}", "expected I16");
    fail("fn f(x:u32)->u32{return -x;}", "signed integer");
    f("fn f(x:i16)->bool{return -1<=x;}");
    f("fn f(x:i8)->bool{return (-128)==x;}");
    f("fn f(x:u16)->bool{return x==65535;}");
}
#[test]
fn arrays_calls_and_index_widths() {
    let p = lower_src(
        "fn main()->i8{return take([-128,127]);} #[total] fn take(xs:[i8;2])->i8{return xs[0];}",
    )
    .unwrap();
    let main = &p.functions[0];
    let bb = &main.blocks[0];
    assert!(bb.statements.iter().any(
        |s| matches!(s,Statement::Call{args,..} if args[0].ty==Ty::Array(Box::new(Ty::I8),2))
    ));
    f("fn f()->u8{return [255,2][0];}");
    f("fn f(x:u32)->bool{return [1,2][0]==x;}");
    f("fn f(a:[i8;2],i:u64)->i8{return a[i];}");
    f("fn f(mut a:[u8;2],i:i64){a[i]=255;}");
    fail(
        "fn f(a:[i8;2],i:u8)->i8{return a[i];}",
        "index must be i64 or u64",
    );
    fail(
        "fn f(mut a:[u8;2],i:i16){a[i]=255;}",
        "index must be i64 or u64",
    );
    fail("fn f(a:[u8;2])->i8{return a[0];}", "expected I8");
    fail(
        "fn main()->i8{let a:[u8;2]=[1,2];return take(a);} #[total] fn take(xs:[i8;2])->i8{return xs[0];}",
        "expected Array(I8, 2)",
    );
}
#[test]
fn narrow_specs_quantified_variables_and_totality_measure_types() {
    let fun = f(
        "#[total] fn f(mut n:u8)->u8 ensures {forall i:u8 in 0..n {i<255}} {while n>0 invariant {n<=255} decreases {n} {n=n-1;}return n;}",
    );
    let header = fun.blocks.iter().find(|b| b.decreases.is_some()).unwrap();
    assert_eq!(header.decreases.as_ref().unwrap().ty, Ty::U8);
    let ExprKind::Quantifier {
        local,
        lower,
        upper,
        ..
    } = &fun.ensures[0].kind
    else {
        panic!()
    };
    assert_eq!(fun.locals[*local].ty, Ty::U8);
    assert_eq!(lower.ty, Ty::U8);
    assert_eq!(upper.ty, Ty::U8);
    let fun = f("fn f(n:i8)->i8 ensures {result+1==old(n)+1} {return n;}");
    assert!(
        !fun.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s, Statement::Check { .. }))
    );
    fail(
        "fn f(n:i8)->i8 requires {n<=128} {return n;}",
        "cannot be represented",
    );
    fail(
        "fn f(a:[i8;2],i:i8)->i8 ensures {result==a[i]} {return a[0];}",
        "index must",
    );
}

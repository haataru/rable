use rable_mir::{
    BasicBlock, BinOp as B, Expr, ExprKind as E, Function, Local, Program, Terminator, Ty, UnOp,
};
use rable_semantics::{Outcome, Value, execute};
fn expr(ty: Ty, kind: E) -> Expr {
    Expr { ty, kind }
}
fn local(ty: &Ty, id: usize) -> Expr {
    expr(ty.clone(), E::Local(id))
}
fn lit(ty: &Ty, value: i128) -> Expr {
    expr(ty.clone(), E::Int(value))
}
fn bin(ty: &Ty, op: B, a: Expr, b: Expr) -> Expr {
    expr(ty.clone(), E::Binary(op, Box::new(a), Box::new(b)))
}
fn unary(ty: &Ty, a: Expr) -> Expr {
    expr(ty.clone(), E::Unary(UnOp::BitNot, Box::new(a)))
}
fn program(params: &[Ty], ret: Expr) -> Program {
    Program {
        functions: vec![Function {
            name: "test".into(),
            params: (0..params.len()).collect(),
            locals: params
                .iter()
                .enumerate()
                .map(|(i, ty)| Local {
                    name: format!("a{i}"),
                    ty: ty.clone(),
                    mutable: false,
                })
                .collect(),
            ret: ret.ty.clone(),
            blocks: vec![BasicBlock {
                statements: vec![],
                invariants: vec![],
                decreases: None,
                terminator: Terminator::Return(ret),
            }],
            entry: 0,
            requires: vec![],
            ensures: vec![],
            total: true,
            verified: false,
        }],
    }
}
fn run(p: &Program, args: &[Value]) -> Outcome {
    execute(p, "test", args, 10_000)
}
fn trap(p: &Program, args: &[Value], reason: &str) {
    match run(p, args) {
        Outcome::Trapped(s) => assert!(s.contains(reason), "{s:?} expected {reason:?}"),
        out => panic!("{out:?} expected trap {reason:?}"),
    }
}
fn value(ty: &Ty, n: i128) -> Value {
    match ty {
        Ty::I8 => Value::I8(n.try_into().unwrap()),
        Ty::U8 => Value::U8(n.try_into().unwrap()),
        Ty::I16 => Value::I16(n.try_into().unwrap()),
        Ty::U16 => Value::U16(n.try_into().unwrap()),
        Ty::I32 => Value::I32(n.try_into().unwrap()),
        Ty::U32 => Value::U32(n.try_into().unwrap()),
        Ty::I64 => Value::I64(n.try_into().unwrap()),
        Ty::U64 => Value::U64(n.try_into().unwrap()),
        _ => panic!("noninteger"),
    }
}
fn types() -> [Ty; 8] {
    [
        Ty::I8,
        Ty::U8,
        Ty::I16,
        Ty::U16,
        Ty::I32,
        Ty::U32,
        Ty::I64,
        Ty::U64,
    ]
}
fn word_result(ty: &Ty, n: i128) -> Value {
    let width = ty.integer_width().unwrap();
    let modulus = 1i128 << width;
    let word = n.rem_euclid(modulus);
    value(
        ty,
        if ty.is_signed_integer() && word >= modulus / 2 {
            word - modulus
        } else {
            word
        },
    )
}
#[test]
fn exact_bitwise_operations_all_widths_and_extrema() {
    for ty in types() {
        let (lo, hi) = ty.integer_bounds().unwrap();
        let data = [lo, hi, 0, 1, hi / 3];
        let unary = program(std::slice::from_ref(&ty), unary(&ty, local(&ty, 0)));
        for a in data {
            assert_eq!(
                run(&unary, &[value(&ty, a)]),
                Outcome::Returned(word_result(&ty, !a))
            );
        }
        for op in [B::BitAnd, B::BitOr, B::BitXor] {
            let p = program(
                &[ty.clone(), ty.clone()],
                bin(&ty, op, local(&ty, 0), local(&ty, 1)),
            );
            for a in data {
                for b in data {
                    let expected = match op {
                        B::BitAnd => a & b,
                        B::BitOr => a | b,
                        B::BitXor => a ^ b,
                        _ => unreachable!(),
                    };
                    assert_eq!(
                        run(&p, &[value(&ty, a), value(&ty, b)]),
                        Outcome::Returned(word_result(&ty, expected))
                    );
                }
            }
        }
    }
}
#[test]
fn all_8bit_values_every_valid_shift_and_width_extrema() {
    for ty in types() {
        let width = ty.integer_width().unwrap();
        let (lo, hi) = ty.integer_bounds().unwrap();
        let data: Vec<_> = if width == 8 {
            (lo..=hi).collect()
        } else {
            vec![lo, hi, 0, 1, hi / 3]
        };
        for op in [B::Shl, B::Shr] {
            let p = program(
                &[ty.clone(), Ty::U64],
                bin(&ty, op, local(&ty, 0), local(&Ty::U64, 1)),
            );
            for a in &data {
                for n in 0..width {
                    let expected = if op == B::Shl { a << n } else { a >> n };
                    assert_eq!(
                        run(&p, &[value(&ty, *a), Value::U64(n.into())]),
                        Outcome::Returned(word_result(&ty, expected))
                    );
                }
            }
            for count in [u64::from(width), u64::MAX] {
                trap(
                    &p,
                    &[value(&ty, hi), Value::U64(count)],
                    "shift count out of range",
                );
            }
        }
    }
}
#[test]
fn spec_bitwise_requires_finite_operands_but_lazy_branch_preserves_definedness() {
    let out = lit(&Ty::I8, 0);
    let mut p = program(&[], out.clone());
    let large = bin(&Ty::I8, B::Add, lit(&Ty::I8, 127), lit(&Ty::I8, 1));
    let negative_count = bin(&Ty::U64, B::Sub, lit(&Ty::U64, 0), lit(&Ty::U64, 1));
    let invalid = [
        (
            unary(&Ty::I8, large.clone()),
            "bitwise operand out of range",
        ),
        (
            bin(&Ty::I8, B::BitAnd, lit(&Ty::I8, 0), large.clone()),
            "bitwise operand out of range",
        ),
        (
            bin(&Ty::I8, B::BitOr, large, lit(&Ty::I8, 0)),
            "bitwise operand out of range",
        ),
        (
            bin(&Ty::I8, B::Shr, lit(&Ty::I8, 0), negative_count),
            "shift count out of range",
        ),
    ];
    for (e, label) in invalid {
        let eq = bin(&Ty::Bool, B::Eq, e, out.clone());
        p.functions[0].ensures = vec![eq.clone()];
        trap(&p, &[], label);
        p.functions[0].ensures = vec![bin(&Ty::Bool, B::Or, expr(Ty::Bool, E::Bool(true)), eq)];
        assert_eq!(run(&p, &[]), Outcome::Returned(Value::I8(0)));
    }
    let overflowing = program(
        &[],
        bin(&Ty::I8, B::Add, lit(&Ty::I8, 127), lit(&Ty::I8, 1)),
    );
    trap(&overflowing, &[], "machine integer overflow");
}
#[test]
fn malformed_bitwise_annotations_rejected_even_in_lazy_dead_spec() {
    let mut p = program(&[], lit(&Ty::I8, 0));
    let wrong = [
        bin(&Ty::I8, B::BitAnd, lit(&Ty::I8, 1), lit(&Ty::U8, 1)),
        bin(&Ty::I8, B::Shl, lit(&Ty::I8, 1), lit(&Ty::I8, 1)),
        bin(&Ty::U8, B::BitXor, lit(&Ty::I8, 1), lit(&Ty::I8, 1)),
        unary(&Ty::Bool, expr(Ty::Bool, E::Bool(true))),
    ];
    for e in wrong {
        let eq = bin(&Ty::Bool, B::Eq, e.clone(), e);
        p.functions[0].ensures = vec![bin(&Ty::Bool, B::Or, expr(Ty::Bool, E::Bool(true)), eq)];
        trap(&p, &[], "bitwise operand type mismatch");
    }
}
#[test]
fn false_postcondition_replays_actual_truncated_signed_word() {
    let ty = Ty::I8;
    let mut p = program(
        std::slice::from_ref(&ty),
        bin(&ty, B::Shl, local(&ty, 0), lit(&Ty::U64, 1)),
    );
    p.functions[0].ensures = vec![bin(
        &Ty::Bool,
        B::Eq,
        expr(ty.clone(), E::Result),
        expr(ty.clone(), E::Old(0)),
    )];
    trap(&p, &[Value::I8(64)], "postcondition false");
    assert_eq!(run(&p, &[Value::I8(0)]), Outcome::Returned(Value::I8(0)));
    let old = expr(ty.clone(), E::Old(0));
    p.functions[0].ensures = vec![bin(
        &Ty::Bool,
        B::Eq,
        expr(ty.clone(), E::Result),
        bin(&ty, B::Shl, old, lit(&Ty::U64, 1)),
    )];
    assert_eq!(
        run(&p, &[Value::I8(64)]),
        Outcome::Returned(Value::I8(-128))
    );
}

#[test]
fn parsed_source_bitwise_contracts_preserve_typed_machine_semantics() {
    let source = r#"
#[total] fn test(x:i8,count:u64)->i8
    requires{count<8}
    ensures{result == ((~old(x) & 127) << count) >> count}
{
    return ((~x & 127) << count) >> count;
}"#;
    let ast = rable_syntax::parse(source).unwrap();
    let p = rable_mir::lower(&ast).unwrap();
    for x in i8::MIN..=i8::MAX {
        for count in 0..8 {
            let expected = ((!x & 127) << count) >> count;
            assert_eq!(
                run(&p, &[Value::I8(x), Value::U64(count)]),
                Outcome::Returned(Value::I8(expected))
            );
        }
    }
    let ast = rable_syntax::parse("fn test(x:u16,count:u64)->u16 { return x << count; }").unwrap();
    let p = rable_mir::lower(&ast).unwrap();
    trap(&p, &[Value::U16(3), Value::U64(16)], "shift check #");
    trap(&p, &[Value::U16(3), Value::U64(u64::MAX)], "shift check #");
}

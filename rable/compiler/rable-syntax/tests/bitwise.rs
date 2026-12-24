use rable_syntax::{BinOp, Expr, ExprKind, StmtKind, Type, UnOp, parse};

fn ret(source: &str) -> Expr {
    let source = format!("fn f() {{return {source};}}");
    let f = parse(&source).unwrap().functions.remove(0);
    let StmtKind::Return(Some(e)) = f.body.into_iter().next().unwrap().kind else {
        panic!()
    };
    e
}

fn bin(node: &Expr, op: BinOp) -> (&Expr, &Expr) {
    let ExprKind::Binary(actual, left, right) = &node.kind else {
        panic!("expected {op:?}, got {:?}", node.kind)
    };
    assert_eq!(*actual, op);
    (left, right)
}

#[test]
fn arithmetic_shift_bitwise_comparison_and_boolean_precedence() {
    // Tightest unary, product, sum, shift, &, ^, |, comparison, boolean.
    let e = ret("a || b && c == d < e | f ^ g & h << i + j * ~k");
    let (_, and) = bin(&e, BinOp::Or);
    let (_, eq) = bin(and, BinOp::And);
    let (_, relation) = bin(eq, BinOp::Eq);
    let (_, or) = bin(relation, BinOp::Lt);
    let (_, xor) = bin(or, BinOp::BitOr);
    let (_, and) = bin(xor, BinOp::BitXor);
    let (_, shift) = bin(and, BinOp::BitAnd);
    let (_, add) = bin(shift, BinOp::Shl);
    let (_, mul) = bin(add, BinOp::Add);
    let (_, not) = bin(mul, BinOp::Mul);
    assert!(
        matches!(&not.kind,ExprKind::Unary(UnOp::BitNot,operand) if operand.kind==ExprKind::Var("k".into()))
    );
}

#[test]
fn shifts_and_bitwise_chains_associate_left_and_have_exact_spans() {
    let source = "/* 🌱 */ fn f(){return a<<b >> c | ~d ^ e & f;}";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    let (shift, xor) = bin(e, BinOp::BitOr);
    let (left, _) = bin(shift, BinOp::Shr);
    bin(left, BinOp::Shl);
    let (not, and) = bin(xor, BinOp::BitXor);
    bin(and, BinOp::BitAnd);
    assert_eq!(&source[e.span.start..e.span.end], "a<<b >> c | ~d ^ e & f");
    assert_eq!(&source[left.span.start..left.span.end], "a<<b");
    assert_eq!(&source[shift.span.start..shift.span.end], "a<<b >> c");
    assert_eq!(&source[not.span.start..not.span.end], "~d");

    let e = ret("a & b & c");
    let (left, _) = bin(&e, BinOp::BitAnd);
    bin(left, BinOp::BitAnd);
    let e = ret("a ^ b ^ c");
    let (left, _) = bin(&e, BinOp::BitXor);
    bin(left, BinOp::BitXor);
    let e = ret("a | b | c");
    let (left, _) = bin(&e, BinOp::BitOr);
    bin(left, BinOp::BitOr);
}

#[test]
fn bitwise_and_keeps_prefix_borrow_and_logical_operators_distinct() {
    let e = ret("&mut data[i]");
    assert!(
        matches!(&e.kind,ExprKind::Borrow{mutable:true,expr} if matches!(expr.kind,ExprKind::Index(_,_)))
    );
    let e = ret("a & &b");
    let (_, borrow) = bin(&e, BinOp::BitAnd);
    assert!(
        matches!(&borrow.kind,ExprKind::Borrow{mutable:false,expr} if expr.kind==ExprKind::Var("b".into()))
    );
    let e = ret("a&&b||c");
    let (and, _) = bin(&e, BinOp::Or);
    bin(and, BinOp::And);
    let e = ret("!~x");
    assert!(
        matches!(&e.kind,ExprKind::Unary(UnOp::Not,value) if matches!(value.kind,ExprKind::Unary(UnOp::BitNot,_)))
    );
}

#[test]
fn nested_type_closers_and_explicit_generic_sum_paths_keep_existing_meaning() {
    let e = ret("helper::<Outer<Inner<u8>>>(x) >> 3");
    let (call, _) = bin(&e, BinOp::Shr);
    let ExprKind::GenericCall { type_args, .. } = &call.kind else {
        panic!()
    };
    assert_eq!(
        type_args,
        &[Type::Named(
            "Outer".into(),
            vec![Type::Named("Inner".into(), vec![Type::U8])]
        )]
    );
    let e = ret("Option::<Box<u16>>::Some(x << 2)");
    let ExprKind::EnumConstruct {
        type_args, args, ..
    } = &e.kind
    else {
        panic!()
    };
    assert_eq!(type_args, &[Type::Named("Box".into(), vec![Type::U16])]);
    bin(&args[0], BinOp::Shl);
    let e = ret("new Box<Inner<u8>>{value:(x >> 2) | y}");
    let ExprKind::Record {
        type_args, fields, ..
    } = &e.kind
    else {
        panic!()
    };
    assert_eq!(type_args, &[Type::Named("Inner".into(), vec![Type::U8])]);
    let (shift, _) = bin(&fields[0].1, BinOp::BitOr);
    bin(shift, BinOp::Shr);
    let e = ret("a < b > c");
    let (left, _) = bin(&e, BinOp::Gt);
    bin(left, BinOp::Lt);
}

#[test]
fn separated_angles_and_malformed_operators_reject_at_exact_token() {
    for (expr, token) in [
        ("a > > b", ">"),
        ("a < /* comment */ < b", "<"),
        ("a >\n> b", ">"),
        ("a<<<b", "<"),
        ("a>>>b", ">"),
        ("a>>", ";"),
        ("a<<=", "<="),
        ("a | |b", "|"),
        ("a ^^ b", "^"),
        ("~", ";"),
    ] {
        let source = format!("fn f() {{return {expr};}}");
        let d = parse(&source).unwrap_err().remove(0);
        assert_eq!(&source[d.span.start..d.span.end], token, "{source}: {d:?}");
    }
}

#[test]
fn shift_pairs_count_as_two_tokens_against_expression_budget() {
    let accepted = (0..64).map(|_| "a").collect::<Vec<_>>().join("<<");
    assert!(parse(&format!("fn f() {{return {accepted};}}")).is_ok()); // 190 tokens
    let rejected = (0..65).map(|_| "a").collect::<Vec<_>>().join("<<");
    let d = parse(&format!("fn f() {{return {rejected};}}"))
        .unwrap_err()
        .remove(0);
    assert!(d.message.contains("expression token limit"));
}

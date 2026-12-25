use rable_syntax::{ConstArgument, ExprKind, StmtKind, Type, UnOp, parse};

#[test]
fn radices_and_digit_separators_produce_exact_unsuffixed_values() {
    for (spelling, expected) in [
        ("0xFF", 255i128),
        ("0xdead_BEEF", 0xdead_beef),
        ("0b1010_0101", 165),
        ("0o755", 493),
        ("1_000_000", 1_000_000),
        ("00_000", 0),
        ("0xffff_ffff_ffff_ffff", u64::MAX as i128),
        ("0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff", i128::MAX),
    ] {
        let source = format!("fn f()->u64{{return {spelling};}}");
        let p = parse(&source).unwrap();
        let StmtKind::Return(Some(e)) = &p.functions[0].body[0].kind else {
            panic!()
        };
        assert_eq!(e.kind, ExprKind::Int(expected));
        assert_eq!(&source[e.span.start..e.span.end], spelling);
    }
    let p = parse("fn f()->i64{return -0x80;}").unwrap();
    let StmtKind::Return(Some(e)) = &p.functions[0].body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind, ExprKind::Unary(UnOp::Neg, value) if value.kind == ExprKind::Int(128))
    );
}

#[test]
fn every_integer_position_uses_the_same_radix_syntax() {
    let source = "struct Buf<const N:u64>{data:[u8;N]} fn f(a:[u8;0b100],b:Buf<const 0x4>){let x=payload(v, E::V, 0o2);}";
    let program = parse(source).unwrap();
    let f = &program.functions[0];
    assert_eq!(f.params[0].ty, Type::Array(Box::new(Type::U8), 4));
    assert_eq!(
        f.params[1].ty,
        Type::Named(
            "Buf".into(),
            vec![Type::ConstArg(ConstArgument::Literal(4))]
        )
    );
    let StmtKind::Let { value, .. } = &f.body[0].kind else {
        panic!()
    };
    assert!(matches!(value.kind, ExprKind::Payload { index: 2, .. }));
}

#[test]
fn malformed_digits_and_separators_are_rejected_at_the_whole_literal() {
    for spelling in [
        "0x", "0b2", "0o8", "0x1g", "0x_1", "1_", "1__2", "0b10_2", "0x10__ff", "0o1_",
    ] {
        let source = format!("fn f()->u64{{return {spelling};}}");
        let errors = parse(&source).unwrap_err();
        let e = &errors[0];
        assert!(
            e.message.contains("invalid integer literal"),
            "{source}: {e:?}"
        );
        assert_eq!(&source[e.span.start..e.span.end], spelling);
    }
}

#[test]
fn literal_range_diagnostics_remain_context_specific() {
    let wide = "0x1_0000_0000_0000_0000_0000_0000_0000_0000";
    for (source, message) in [
        (
            format!("fn f()->i64{{return {wide};}}"),
            "integer literal too large",
        ),
        (
            String::from("fn f()->i64{return 0x80000000000000000000000000000000;}"),
            "integer literal too large",
        ),
        (format!("fn f(a:[u8;{wide}]){{}}"), "array length too large"),
        (
            format!("fn f(a:Buf<const {wide}>){{}}"),
            "const argument must fit u64",
        ),
        (
            format!("fn f(){{let x=payload(v,E::V,{wide});}}"),
            "payload index too large",
        ),
    ] {
        let err = parse(&source).unwrap_err();
        assert_eq!(err[0].message, message, "{source}");
    }
}

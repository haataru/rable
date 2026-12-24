use rable_syntax::*;

fn ret(e: &str) -> Expr {
    let source = format!("fn test() -> i64 {{ return {e}; }}");
    let mut p = parse(&source)
        .expect("expression should parse")
        .functions
        .remove(0);
    match p.body.remove(0).kind {
        StmtKind::Return(Some(e)) => e,
        v => panic!("not return: {v:?}"),
    }
}

#[test]
fn syntax_trees_cover_declarations_and_annotations() {
    let s = r#"/* 🌱 */ struct Pair<L,R> {left: L, right: R,}
enum Maybe<T> { None, Some(T), Pair(T, T), }
#[verified] #[total]
fn search<T>(mut pos: i64, data: &[T]) -> bool
requires { pos >= 0 } requires { pos <= data.len() }
ensures { result || exists i: i64 in old(pos)..data.len() { i == pos } }
decreases { data.len() - pos }
{
    while pos < len(data) invariant { pos >= 0 } decreases { len(data) - pos } {
        if pos == 2 { return true; } else if pos > 2 { return false; }
        pos = pos + 1;
    }
    assert(pos == data.len());
    return false;
}"#;
    let p = parse(s).unwrap();
    let pair = &p.structs[0];
    assert_eq!(pair.generics, ["L", "R"]);
    assert_eq!(pair.fields[0].ty, Type::Named("L".into(), vec![]));
    assert!(s[pair.span.start..pair.span.end].starts_with("struct"));
    assert_eq!(p.enums[0].variants[2].1.len(), 2);
    let f = &p.functions[0];
    assert!(f.total && f.verified);
    assert_eq!(f.requires.len(), 2);
    assert!(f.decreases.is_some());
    assert!(f.params[0].mutable);
    assert_eq!(
        f.params[1].ty,
        Type::Ref {
            mutable: false,
            inner: Box::new(Type::Slice(Box::new(Type::Named("T".into(), vec![]))))
        }
    );
    assert_eq!(f.ensures.len(), 1);
    let ExprKind::Binary(BinOp::Or, _, q) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(matches!(
        q.kind,
        ExprKind::Quantifier {
            universal: false,
            ..
        }
    ));
    assert!(
        matches!(f.body[0].kind, StmtKind::While { ref invariants, decreases:Some(_), .. } if invariants.len()==1)
    );
}

#[test]
fn precedence_and_associativity() {
    let e = ret("a - b - c * -d");
    let ExprKind::Binary(BinOp::Sub, l, r) = e.kind else {
        panic!()
    };
    assert!(matches!(l.kind, ExprKind::Binary(BinOp::Sub, ..)));
    let ExprKind::Binary(BinOp::Mul, _, d) = r.kind else {
        panic!()
    };
    assert!(matches!(d.kind, ExprKind::Unary(UnOp::Neg, _)));
    let e = ret("a || b && c == d < e");
    let ExprKind::Binary(BinOp::Or, _, r) = e.kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::And, _, r) = r.kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, _, r) = r.kind else {
        panic!()
    };
    assert!(matches!(r.kind, ExprKind::Binary(BinOp::Lt, _, _)));
}

#[test]
fn arrays_borrows_quantifiers_and_qualified_calls() {
    let s = "fn f(x: Outer<Inner<u64>>, y: &mut [i64; 4]) { let mut buf: [i64; 2] = [1,2,]; let ap = &mut buf[0]; *ap = Vec::at(y, 1); assert(forall i: i64 in 0..2 { buf[i] >= 0 }); return; }";
    let p = parse(s).unwrap();
    let f = &p.functions[0];
    assert_eq!(f.ret, Type::Unit);
    let StmtKind::Let {
        mutable: true,
        ty: Some(Type::Array(_, 2)),
        value,
        ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert!(matches!(value.kind, ExprKind::Array(ref a) if a.len()==2));
    let StmtKind::Let { value, .. } = &f.body[1].kind else {
        panic!()
    };
    assert!(matches!(value.kind, ExprKind::Borrow { mutable: true, .. }));
    let StmtKind::Assign { target, value } = &f.body[2].kind else {
        panic!()
    };
    assert!(matches!(target.kind, ExprKind::Deref(_)));
    assert!(matches!(value.kind,ExprKind::Call(ref n,_) if n=="Vec::at"));
    let StmtKind::Assert(q) = &f.body[3].kind else {
        panic!()
    };
    assert!(matches!(
        q.kind,
        ExprKind::Quantifier {
            universal: true,
            ..
        }
    ));
    assert!(matches!(f.body[4].kind, StmtKind::Return(None)));
}

#[test]
fn byte_spans_include_delimiters_not_following_comments() {
    let s = "// я\nfn f() -> i64 { return (12 /* ok */ + 5); }";
    let p = parse(s).unwrap();
    let f = &p.functions[0];
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    assert_eq!(&s[f.span.start..f.span.end], &s[6..]);
    assert_eq!(&s[e.span.start..e.span.end], "(12 /* ok */ + 5)");
    let ExprKind::Binary(_, a, b) = &e.kind else {
        panic!()
    };
    assert_eq!(&s[a.span.start..a.span.end], "12");
    assert_eq!(&s[b.span.start..b.span.end], "5");
}

#[test]
fn malformed_sources_are_deterministic_and_dont_lose_tokens() {
    for s in [
        "#[mystery] fn f() {}",
        "#[total] #[total] fn f() {}",
        "#[verified] struct X {}",
        "fn f() { return 1 }",
        "fn f() { assert(); }",
        "fn f(x:[u64;-1]) {}",
        "fn f() { while true decreases { 2 } decreases { 2 } {} }",
        "enum E { X(u64 bool) }",
        "fn f() { return 340282366920938463463374607431768211456; }",
        "fn f() { let x = true; λ }",
        "fn f() { return true; } trailing",
        "fn f() { return 1..=4; }",
        "fn f() { let a = 1foo; }",
        "fn f() { a.foo(); }",
        "fn f() { let x = ; }",
        "fn f() {} /* not closed",
        "fn if() {}",
        "fn f<T,>() { return forall i in 0..1 { true }; }",
    ] {
        let d = parse(s).expect_err(s);
        assert_eq!(d, parse(s).unwrap_err());
        let span = d[0].span;
        assert!(span.start <= span.end && s.get(span.start..span.end).is_some());
    }
    let s = "fn f() { λ }";
    let d = parse(s).unwrap_err();
    assert_eq!(&s[d[0].span.start..d[0].span.end], "λ");
    let s = "fn f() {";
    let d = parse(s).unwrap_err();
    assert_eq!(
        d[0].span,
        Span {
            start: s.len(),
            end: s.len()
        }
    );
}

#[test]
fn limit_diagnostics_handle_deep_and_long_expressions() {
    for e in [
        format!("{}1{}", "(".repeat(200), ")".repeat(200)),
        "a+".repeat(2000) + "a",
        "foo.len()".to_owned() + &".len()".repeat(1000),
    ] {
        assert!(
            parse(&format!("fn f() {{return {e};}}")).unwrap_err()[0]
                .message
                .contains("limit")
        );
    }
}

#[test]
fn ordinal_compact_inputs_terminate_and_keep_utf8_spans() {
    // Deterministic corpus, including valid declarations followed by malformed syntax.
    let alphabet = [
        "0", "fn", "x", "{", "}", "-", "/", "[", "]", "(", ")", "λ", "&", "..", ";", " ", "/*",
        "*/", "\n", "!=", "#", "=", "\u{0}",
    ];
    let mut state = 0xa897dcf1u32;
    for width in 0..512 {
        let mut s = if width % 2 == 0 {
            "fn f() { return ".to_owned()
        } else {
            String::new()
        };
        for _ in 0..width % 35 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            s.push_str(alphabet[state as usize % alphabet.len()]);
        }
        if let Err(d) = parse(&s) {
            let span = d[0].span;
            assert!(s.get(span.start..span.end).is_some());
        }
    }
}

#[test]
fn syntax_budget_counts_a_final_postfix_delimiter() {
    // One identifier, 47 occurrences of four-token .len(), and one
    // three-token [0]. Exactly 192 tokens should parse. The type checker
    // independently rejects the nonsensical indexing.
    let expression = "a".to_owned() + &".len()".repeat(47) + "[0]";
    assert!(matches!(ret(&expression).kind, ExprKind::Index(_, _)));
    let too_long = format!("fn f() {{return {expression}[0];}}");
    assert!(parse(&too_long).unwrap_err()[0].message.contains("limit"));
}

#[test]
fn mir_facing_ast_preserves_control_flow_and_contract_syntax() {
    let source = r#"
#[verified] #[total]
fn search(mut lo: i64, data: [i64; 4]) -> i64
  requires { 0 <= lo && lo <= len(data) }
  ensures { old(lo) <= result && result <= data.len() }
  ensures { forall j: i64 in old(lo)..result { data[j] < 6 } }
{
    while lo < data.len() && data[lo] < 6
      invariant { 0 <= lo && lo <= data.len() }
      invariant { old(lo) <= lo }
      decreases { data.len() - lo }
    {
        lo = lo + 1;
    }
    return lo;
}
"#;
    let program = parse(source).unwrap();
    let f = &program.functions[0];
    assert!(f.total && f.verified);
    assert_eq!(f.params[1].ty, Type::Array(Box::new(Type::I64), 4));
    let ExprKind::Quantifier {
        universal: true,
        lower,
        upper,
        ..
    } = &f.ensures[1].kind
    else {
        panic!()
    };
    assert!(matches!(lower.kind, ExprKind::Old(_)));
    assert!(matches!(upper.kind, ExprKind::Result));
    let StmtKind::While {
        condition,
        invariants,
        decreases,
        body,
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert!(matches!(condition.kind, ExprKind::Binary(BinOp::And, _, _)));
    assert_eq!(invariants.len(), 2);
    assert!(matches!(
        decreases.as_ref().unwrap().kind,
        ExprKind::Binary(BinOp::Sub, _, _)
    ));
    assert!(matches!(body[0].kind, StmtKind::Assign { .. }));
    // Contract validity is deliberately deferred: old() in the loop
    // invariant is structurally representable but rejected by this MIR.
}

#[test]
fn exact_error_spans_on_malformed_contracts() {
    for (source, offending, message) in [
        (
            "#[unknown] fn f() {}",
            "unknown",
            "unknown or repeated function attribute",
        ),
        ("fn f() ensures { true false } {}", "false", "expected `}`"),
        (
            "fn f() decreases { 4 } decreases { 2 } {}",
            "decreases",
            "repeated decreases clause",
        ),
        (
            "fn f() { let x = 340282366920938463463374607431768211456; }",
            "340282366920938463463374607431768211456",
            "integer literal too large",
        ),
    ] {
        let diagnostic = &parse(source).unwrap_err()[0];
        assert_eq!(
            &source[diagnostic.span.start..diagnostic.span.end],
            offending
        );
        assert_eq!(diagnostic.message, message);
    }
}

#[test]
fn explicit_calls_preserve_nested_arguments_and_operator_precedence() {
    // All calls remain explicit AST nodes, in lexical order. The MIR lowerer
    // determines their executable evaluation order and enforces short-circuit.
    let e = ret("outer(first(1), second(2 + 3), third(),) * last(4) + 5");
    let ExprKind::Binary(BinOp::Add, product, five) = e.kind else {
        panic!()
    };
    assert!(matches!(five.kind, ExprKind::Int(5)));
    let ExprKind::Binary(BinOp::Mul, outer, last) = product.kind else {
        panic!()
    };
    assert!(matches!(last.kind,ExprKind::Call(ref n, ref a) if n=="last" && a.len()==1));
    let ExprKind::Call(n, args) = outer.kind else {
        panic!()
    };
    assert_eq!(n, "outer");
    assert_eq!(args.len(), 3);
    assert!(
        matches!(args[0].kind,ExprKind::Call(ref n, ref a) if n=="first" && matches!(a[0].kind,ExprKind::Int(1)))
    );
    let ExprKind::Call(n, a) = &args[1].kind else {
        panic!()
    };
    assert_eq!(n, "second");
    assert!(matches!(a[0].kind, ExprKind::Binary(BinOp::Add, _, _)));
    assert!(matches!(args[2].kind,ExprKind::Call(ref n, ref a) if n=="third" && a.is_empty()));
}

#[test]
fn call_nodes_keep_argument_byte_spans_and_short_circuit_tree() {
    let source = "fn main() -> bool { return takes(1, g(2)) && !check(false); }";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::And, left, right) = &e.kind else {
        panic!()
    };
    let ExprKind::Call(name, args) = &left.kind else {
        panic!()
    };
    assert_eq!(name, "takes");
    assert_eq!(&source[left.span.start..left.span.end], "takes(1, g(2))");
    assert_eq!(&source[args[0].span.start..args[0].span.end], "1");
    assert_eq!(&source[args[1].span.start..args[1].span.end], "g(2)");
    let ExprKind::Unary(UnOp::Not, check) = &right.kind else {
        panic!()
    };
    assert!(
        matches!(check.kind, ExprKind::Call(ref name, ref args) if name=="check" && matches!(args[0].kind,ExprKind::Bool(false)))
    );
    assert_eq!(&source[right.span.start..right.span.end], "!check(false)");
}

#[test]
fn calls_in_specifications_and_qualified_paths_are_parsed_not_admitted() {
    let source = "#[total] fn calc(x:i64)->i64 requires { helper(x) > 0 } ensures { result > 0 } { return pkg::helper(x); }";
    let f = parse(source).unwrap().functions.remove(0);
    assert!(f.total);
    let ExprKind::Binary(BinOp::Gt, left, _) = &f.requires[0].kind else {
        panic!()
    };
    assert!(matches!(left.kind,ExprKind::Call(ref name,_) if name=="helper"));
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    assert!(matches!(e.kind,ExprKind::Call(ref name,_) if name=="pkg::helper"));
    // The MIR rejects both uses rather than silently dropping them.
}

#[test]
fn call_punctuation_errors_are_not_accepted_as_partial_expressions() {
    for s in ["f(1,,2)", "f(1 2)", "f(1)(2)", "f(,)", "f(1", "f::(1)"] {
        let source = format!("fn main() -> i64 {{ return {s}; }}");
        let d = parse(&source).expect_err(s);
        assert!(source.get(d[0].span.start..d[0].span.end).is_some());
    }
}

fn integer_type_tokens() -> [(&'static str, Type); 8] {
    [
        ("i8", Type::I8),
        ("i16", Type::I16),
        ("i32", Type::I32),
        ("i64", Type::I64),
        ("u8", Type::U8),
        ("u16", Type::U16),
        ("u32", Type::U32),
        ("u64", Type::U64),
    ]
}

#[test]
fn all_fixed_width_types_in_arrays_signatures_and_quantified_contracts() {
    // Surface syntax records the type precisely, leaving semantic bounds and
    // contextual literal typing to the MIR/type checker.
    for (spelling, expected) in integer_type_tokens() {
        let source = format!(
            "fn f(x:{spelling}, data:[{spelling};4], r:&[{spelling}]) -> {spelling} \
             requires {{ x >= 0 }} \
             ensures {{ forall j: {spelling} in 0..2 {{ result >= old(x) }} }} \
             {{ let t:{spelling} = x; return t; }}"
        );
        let f = parse(&source).unwrap().functions.remove(0);
        assert_eq!(f.params[0].ty, expected);
        assert_eq!(f.params[1].ty, Type::Array(Box::new(expected.clone()), 4));
        assert_eq!(
            f.params[2].ty,
            Type::Ref {
                mutable: false,
                inner: Box::new(Type::Slice(Box::new(expected.clone())))
            }
        );
        assert_eq!(f.ret, expected);
        let ExprKind::Quantifier { ty, universal, .. } = &f.ensures[0].kind else {
            panic!("expected quantified contract")
        };
        assert!(*universal);
        assert_eq!(ty, &expected);
        let StmtKind::Let { ty: Some(ty), .. } = &f.body[0].kind else {
            panic!("expected typed local")
        };
        assert_eq!(ty, &expected);
    }
}

#[test]
fn primitive_type_names_are_reserved_in_every_identifier_position() {
    for (spelling, _) in integer_type_tokens()
        .into_iter()
        .chain([("bool", Type::Bool)])
    {
        for source in [
            format!("fn {spelling}() {{}}"),
            format!("fn f({spelling}: i64) {{}}"),
            format!("fn f<{spelling}>() {{}}"),
            format!("struct {spelling} {{}}"),
            format!("enum E {{ {spelling} }}"),
            format!("fn f() {{ let {spelling} = 0; }}"),
            format!("fn f() ensures {{forall {spelling}: i64 in 0..1 {{true}}}} {{}}"),
            format!("fn f() {{ return {spelling}; }}"),
        ] {
            let error = parse(&source).expect_err(&source).remove(0);
            assert_eq!(&source[error.span.start..error.span.end], spelling);
        }
        // Prefixes of keywords must not be interpreted as built-in types.
        let source = format!("fn {spelling}_helper(x: {spelling}_box) {{}}");
        let f = parse(&source).unwrap().functions.remove(0);
        assert_eq!(f.name, format!("{spelling}_helper"));
        assert_eq!(
            f.params[0].ty,
            Type::Named(format!("{spelling}_box"), vec![])
        );
    }
}

#[test]
fn narrow_integer_literals_and_mixed_types_have_no_new_syntactic_coercions() {
    let source = "fn f(x:i8,y:u8)->i8 { let a:i8 = -128; let b:u8 = 255; return x + y; }";
    let p = parse(source).unwrap();
    let f = &p.functions[0];
    let StmtKind::Let { value: a, .. } = &f.body[0].kind else {
        panic!()
    };
    assert!(matches!(a.kind,ExprKind::Unary(UnOp::Neg, ref n) if n.kind == ExprKind::Int(128)));
    let StmtKind::Let { value: b, .. } = &f.body[1].kind else {
        panic!()
    };
    assert!(matches!(b.kind, ExprKind::Int(255)));
    let StmtKind::Return(Some(e)) = &f.body[2].kind else {
        panic!()
    };
    assert!(matches!(e.kind, ExprKind::Binary(BinOp::Add, _, _)));
    // A type-suffixed literal and Rust-style `as` cast remain unsupported.
    assert!(parse("fn f()->i8{return 7i8;}").is_err());
    assert!(parse("fn f(x:i16)->i8{return x as i8;}").is_err());
}

#[test]
fn explicit_casts_cover_all_fixed_width_integer_types() {
    for (spelling, expected) in integer_type_tokens() {
        let source = format!(
            "fn f(x:i64)->{spelling} ensures {{ result == cast::<{spelling}>(old(x)) }} {{return cast::<{spelling}>(x);}}"
        );
        let p = parse(&source).unwrap();
        let f = &p.functions[0];
        let StmtKind::Return(Some(e)) = &f.body[0].kind else {
            panic!()
        };
        let ExprKind::Cast { target, operand } = &e.kind else {
            panic!()
        };
        assert_eq!(target, &expected);
        assert!(matches!(operand.kind,ExprKind::Var(ref v) if v=="x"));
        assert_eq!(
            &source[e.span.start..e.span.end],
            format!("cast::<{spelling}>(x)")
        );
        assert_eq!(&source[operand.span.start..operand.span.end], "x");
        let ExprKind::Binary(BinOp::Eq, _, r) = &f.ensures[0].kind else {
            panic!()
        };
        assert!(
            matches!(&r.kind, ExprKind::Cast{target, operand} if target == &expected && matches!(operand.kind, ExprKind::Old(_)))
        );
    }
}

#[test]
fn cast_nesting_prefix_and_postfix_preserve_expression_order() {
    let source = "fn f(x:i64) -> u8 {return -cast::<i32>(cast::<u16>(x + 1))[2] * 3 + 4;}";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::Return(Some(expr)) = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Add, left, four) = &expr.kind else {
        panic!()
    };
    assert!(matches!(four.kind, ExprKind::Int(4)));
    let ExprKind::Binary(BinOp::Mul, neg, three) = &left.kind else {
        panic!()
    };
    assert!(matches!(three.kind, ExprKind::Int(3)));
    let ExprKind::Unary(UnOp::Neg, index) = &neg.kind else {
        panic!()
    };
    let ExprKind::Index(outer, two) = &index.kind else {
        panic!()
    };
    assert!(matches!(two.kind, ExprKind::Int(2)));
    let ExprKind::Cast {
        target: Type::I32,
        operand: inner,
    } = &outer.kind
    else {
        panic!()
    };
    let ExprKind::Cast {
        target: Type::U16,
        operand: sum,
    } = &inner.kind
    else {
        panic!()
    };
    assert!(matches!(sum.kind, ExprKind::Binary(BinOp::Add, _, _)));
    assert_eq!(
        &source[outer.span.start..outer.span.end],
        "cast::<i32>(cast::<u16>(x + 1))"
    );
    assert_eq!(
        &source[inner.span.start..inner.span.end],
        "cast::<u16>(x + 1)"
    );
    assert_eq!(
        &source[index.span.start..index.span.end],
        "cast::<i32>(cast::<u16>(x + 1))[2]"
    );
    // This postfix is syntactically valid but MIR rejects indexing an integer.
}

#[test]
fn cast_targets_parse_types_but_do_not_establish_semantic_admission() {
    for (text, expected) in [
        ("bool", Type::Bool),
        ("()", Type::Unit),
        ("[u8;2]", Type::Array(Box::new(Type::U8), 2)),
        (
            "&i8",
            Type::Ref {
                mutable: false,
                inner: Box::new(Type::I8),
            },
        ),
        ("Maybe<u8>", Type::Named("Maybe".into(), vec![Type::U8])),
    ] {
        let expr = ret(&format!("cast::<{text}>(0)"));
        assert!(matches!(expr.kind,ExprKind::Cast{target,..} if target == expected));
    }
}

#[test]
fn malformed_casts_are_rejected_at_exact_offending_tokens() {
    for (text, token, message) in [
        ("cast(1)", "(", "expected `::`"),
        ("cast<i8>(1)", "<", "expected `::`"),
        ("cast::i8(1)", "i8", "expected `<`"),
        ("cast::<i8(1)", "(", "expected `>`"),
        ("cast::<>(1)", ">", "expected an identifier"),
        ("cast::<i8,u8>(1)", ",", "expected `>`"),
        ("cast::<i8>1", "1", "expected `(`"),
        ("cast::<i8>()", ")", "expected an expression"),
        ("cast::<i8>(1,2)", ",", "expected `)`"),
        ("cast::<i8>(1,)", ",", "expected `)`"),
        ("cast::<i8>(1", ";", "expected `)`"),
        ("cast::<i8>(1)(2)", "(", "expected `;`"),
    ] {
        let source = format!("fn f() {{return {text};}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }
}

#[test]
fn cast_keyword_is_reserved_but_identifier_prefixes_are_not() {
    for text in [
        "fn cast() {}",
        "fn f(cast:i64) {}",
        "fn f<cast>() {}",
        "struct cast {}",
        "enum E { cast }",
        "fn f() { let cast = 0; }",
        "fn f() ensures {forall cast:i64 in 0..1 {true}} {}",
        "fn f() {return pkg::cast(1);}",
    ] {
        let err = parse(text).expect_err(text).remove(0);
        assert_eq!(&text[err.span.start..err.span.end], "cast");
    }
    let f = parse("fn cast_helper(x:cast_box) {return cast_item(x);}")
        .unwrap()
        .functions
        .remove(0);
    assert_eq!(f.name, "cast_helper");
    assert!(matches!(f.params[0].ty,Type::Named(ref n,_) if n=="cast_box"));
    assert!(
        matches!(f.body[0].kind,StmtKind::Return(Some(Expr{kind:ExprKind::Call(ref n,_),..})) if n=="cast_item")
    );
}

#[test]
fn record_construction_preserves_source_field_order_and_spans() {
    let source = "struct Point { x:i32,y:i32 } fn f()->i32 {let p:Point=new Point { y: 1 + 2, x: 4, }; return p.x;}";
    let p = parse(source).unwrap();
    assert_eq!(p.structs[0].name, "Point");
    assert_eq!(p.structs[0].fields[0].name, "x");
    assert_eq!(p.structs[0].fields[1].name, "y");
    let f = &p.functions[0];
    let StmtKind::Let {
        ty: Some(Type::Named(name, args)),
        value,
        ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert_eq!(name, "Point");
    assert!(args.is_empty());
    let ExprKind::Record {
        name,
        type_args,
        fields,
    } = &value.kind
    else {
        panic!()
    };
    assert_eq!(name, "Point");
    assert!(type_args.is_empty());
    assert_eq!(&fields[0].0, "y");
    assert_eq!(&fields[1].0, "x");
    assert!(matches!(
        fields[0].1.kind,
        ExprKind::Binary(BinOp::Add, _, _)
    ));
    assert_eq!(
        &source[fields[0].1.span.start..fields[0].1.span.end],
        "1 + 2"
    );
    assert_eq!(
        &source[value.span.start..value.span.end],
        "new Point { y: 1 + 2, x: 4, }"
    );
    let StmtKind::Return(Some(e)) = &f.body[1].kind else {
        panic!()
    };
    let ExprKind::Field(base, name) = &e.kind else {
        panic!()
    };
    assert_eq!(name, "x");
    assert_eq!(&source[base.span.start..base.span.end], "p");
    assert_eq!(&source[e.span.start..e.span.end], "p.x");
}

#[test]
fn nested_record_projections_and_old_value_projections_parse() {
    let source = "fn f(p: Point)->i64 ensures {result == old(p).x} {return new Outer { p: new Point {x: 2} }.p.x;}";
    let f = parse(source).unwrap().functions.remove(0);
    let ExprKind::Binary(BinOp::Eq, _, r) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Field(old, x) = &r.kind else {
        panic!()
    };
    assert_eq!(x, "x");
    assert!(matches!(old.kind, ExprKind::Old(_)));
    assert_eq!(&source[r.span.start..r.span.end], "old(p).x");
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::Field(inner, x) = &e.kind else {
        panic!()
    };
    assert_eq!(x, "x");
    let ExprKind::Field(outer, p) = &inner.kind else {
        panic!()
    };
    assert_eq!(p, "p");
    let ExprKind::Record {
        name,
        type_args,
        fields,
    } = &outer.kind
    else {
        panic!()
    };
    assert_eq!(name, "Outer");
    assert!(type_args.is_empty());
    assert_eq!(&fields[0].0, "p");
    assert!(matches!(&fields[0].1.kind,ExprKind::Record{name,..} if name=="Point"));
    assert_eq!(
        &source[e.span.start..e.span.end],
        "new Outer { p: new Point {x: 2} }.p.x"
    );
    // Nested records are representable syntax but unsupported by phase-9 MIR.
}

#[test]
fn record_constructor_braces_are_distinct_from_condition_and_loop_blocks() {
    let source = "fn f(p:Point)->i64 {if new Point {x:1}.x == p.x {return 1;} else if p.x == 2 {return 2;} else {while new Point {x:0}.x < p.x invariant {true} {return 3;} return 4;}}";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::If {
        condition,
        then_body,
        else_body,
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert!(
        matches!(&condition.kind,ExprKind::Binary(BinOp::Eq,left,right) if matches!(left.kind,ExprKind::Field(_,_)) && matches!(right.kind,ExprKind::Field(_,_)))
    );
    assert_eq!(then_body.len(), 1);
    let StmtKind::If { else_body, .. } = &else_body[0].kind else {
        panic!()
    };
    let StmtKind::While {
        condition,
        invariants,
        body,
        ..
    } = &else_body[0].kind
    else {
        panic!()
    };
    assert!(matches!(&condition.kind, ExprKind::Binary(BinOp::Lt, _, _)));
    assert_eq!(invariants.len(), 1);
    assert_eq!(body.len(), 1);
    // Without an explicit 'new' the identifier belongs to the condition and
    // the following brace begins the block, not a record constructor.
    let f = parse("fn f()->i64 {if p {return 1;} return 0;}")
        .unwrap()
        .functions
        .remove(0);
    assert!(
        matches!(&f.body[0].kind,StmtKind::If{condition,..} if matches!(&condition.kind,ExprKind::Var(n) if n=="p"))
    );
}

#[test]
fn record_projection_coexists_with_length_index_cast_and_unary_postfix() {
    let e = ret("-new Box { data:[1,2], tag:3 }.data[0] + cast::<i64>(p.data.len())");
    let ExprKind::Binary(BinOp::Add, left, right) = e.kind else {
        panic!()
    };
    let ExprKind::Unary(UnOp::Neg, sub) = left.kind else {
        panic!()
    };
    let ExprKind::Index(base, _) = sub.kind else {
        panic!()
    };
    assert!(matches!(base.kind,ExprKind::Field(_,ref name) if name=="data"));
    let ExprKind::Cast { operand, .. } = right.kind else {
        panic!()
    };
    let ExprKind::Len(base) = operand.kind else {
        panic!()
    };
    assert!(matches!(base.kind,ExprKind::Field(_,ref name) if name=="data"));
    assert!(matches!(ret("x.len()").kind, ExprKind::Len(_)));
}

#[test]
fn malformed_record_and_projection_syntax_is_rejected_at_offending_token() {
    for (text, token, message) in [
        ("new {x:1}", "{", "expected an identifier"),
        ("new i64 {x:1}", "i64", "expected an identifier"),
        ("new Point(x:1)", "(", "expected `{`"),
        ("new pkg::Point {x:1}", "::", "expected `{`"),
        ("new Point {x 1}", "1", "expected `:`"),
        ("new Point {x:}", "}", "expected an expression"),
        ("new Point {x:1 y:2}", "y", "expected `,`"),
        ("new Point {x:1,,}", ",", "expected an identifier"),
        ("p.7", "7", "expected an identifier"),
        ("p..x", "..", "expected `;`"),
        ("p.len", ";", "expected `(`"),
        ("p.len(1)", "1", "expected `)`"),
        ("p.x()", "(", "expected `;`"),
    ] {
        let source = format!("fn f() {{return {text};}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }
}

#[test]
fn record_declaration_and_literal_semantic_constraints_are_left_to_mir() {
    // Constructor duplicates, missing/extra fields, field mutation and unknown
    // nominal types are grammatically representable. MIR must reject them.
    let source = "struct Empty {} struct Point {x:i32,x:u32} fn f() {let mut p:Unknown=new Unknown {}; p.x=3; let q=new Point {x:1,x:2}; return;}";
    let p = parse(source).unwrap();
    assert!(p.structs[0].fields.is_empty());
    assert_eq!(p.structs[1].fields[0].name, p.structs[1].fields[1].name);
    let f = &p.functions[0];
    assert!(
        matches!(&f.body[0].kind,StmtKind::Let{value,..} if matches!(&value.kind,ExprKind::Record{fields,..} if fields.is_empty()))
    );
    assert!(
        matches!(&f.body[1].kind,StmtKind::Assign{target,..} if matches!(&target.kind,ExprKind::Field(_,name) if name=="x"))
    );
    let StmtKind::Let { value, .. } = &f.body[2].kind else {
        panic!()
    };
    let ExprKind::Record { fields, .. } = &value.kind else {
        panic!()
    };
    assert_eq!(
        fields.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        ["x", "x"]
    );
}

#[test]
fn new_keyword_is_reserved_and_prefixes_are_ordinary_identifiers() {
    for source in [
        "fn new() {}",
        "fn f(new:i64) {}",
        "fn f<new>() {}",
        "struct new {}",
        "struct X {new:i64}",
        "enum E {new}",
        "fn f() {let new=0;}",
        "fn f() {return p.new;}",
    ] {
        let err = parse(source).expect_err(source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], "new");
    }
    let p = parse("struct new_point {new_x:i64} fn new_fn(p:new_point)->i64 {return p.new_x;}")
        .unwrap();
    assert_eq!(p.structs[0].name, "new_point");
    assert_eq!(p.functions[0].name, "new_fn");
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::Return(Some(Expr{kind:ExprKind::Field(_,name),..})) if name=="new_x")
    );
}

#[test]
fn aggregate_result_contracts_and_direct_call_indexing() {
    let source = "#[total] fn make(x:i64)->[i64;2] ensures {result[0]==old(x)} ensures {result.len()==2} {return [x,x+1];} fn main()->i64 {return make(4)[1];}";
    let p = parse(source).unwrap();
    let make = &p.functions[0];
    assert_eq!(make.ret, Type::Array(Box::new(Type::I64), 2));
    let ExprKind::Binary(BinOp::Eq, left, right) = &make.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&left.kind,ExprKind::Index(base,index) if base.kind==ExprKind::Result && index.kind==ExprKind::Int(0))
    );
    assert!(matches!(&right.kind, ExprKind::Old(_)));
    let ExprKind::Binary(BinOp::Eq, left, _) = &make.ensures[1].kind else {
        panic!()
    };
    assert!(matches!(&left.kind,ExprKind::Len(base) if base.kind==ExprKind::Result));
    let StmtKind::Return(Some(e)) = &p.functions[1].body[0].kind else {
        panic!()
    };
    let ExprKind::Index(call, index) = &e.kind else {
        panic!()
    };
    assert!(
        matches!(&call.kind,ExprKind::Call(name,args) if name=="make" && args[0].kind==ExprKind::Int(4))
    );
    assert_eq!(index.kind, ExprKind::Int(1));
    assert_eq!(&source[call.span.start..call.span.end], "make(4)");
    assert_eq!(&source[e.span.start..e.span.end], "make(4)[1]");
}

#[test]
fn nominal_return_contract_and_direct_call_projection() {
    let source = "struct Pair{x:i64,ok:bool} #[total] fn make(x:i64)->Pair ensures {result.x==old(x)} ensures {result.ok} {return new Pair {ok:true,x:x};} #[total] fn copy(p:Pair)->Pair ensures {result.x==old(p).x} {return p;} fn main()->i64 {return copy(make(6)).x;}";
    let p = parse(source).unwrap();
    let make = &p.functions[0];
    assert_eq!(make.ret, Type::Named("Pair".into(), vec![]));
    let ExprKind::Binary(BinOp::Eq, left, _) = &make.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&left.kind,ExprKind::Field(base,name) if base.kind==ExprKind::Result && name=="x")
    );
    assert!(
        matches!(&make.ensures[1].kind,ExprKind::Field(base,name) if base.kind==ExprKind::Result && name=="ok")
    );
    let ExprKind::Binary(BinOp::Eq, _, right) = &p.functions[1].ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&right.kind,ExprKind::Field(base,name) if matches!(base.kind,ExprKind::Old(_)) && name=="x")
    );
    let StmtKind::Return(Some(e)) = &p.functions[2].body[0].kind else {
        panic!()
    };
    let ExprKind::Field(call, name) = &e.kind else {
        panic!()
    };
    assert_eq!(name, "x");
    let ExprKind::Call(copy, args) = &call.kind else {
        panic!()
    };
    assert_eq!(copy, "copy");
    assert!(
        matches!(&args[0].kind,ExprKind::Call(name,args) if name=="make" && args[0].kind==ExprKind::Int(6))
    );
    assert_eq!(&source[e.span.start..e.span.end], "copy(make(6)).x");
}

#[test]
fn empty_array_return_and_copied_aggregate_result_syntax() {
    let p=parse("#[total] fn empty()->[u8;0] ensures {result.len()==0} {return [];} fn main()->i64 {let a:[u8;0]=empty(); let b=a; assert(b.len()==0); return 0;}").unwrap();
    assert_eq!(p.functions[0].ret, Type::Array(Box::new(Type::U8), 0));
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::Return(Some(Expr{kind:ExprKind::Array(elements),..})) if elements.is_empty())
    );
    assert!(
        matches!(&p.functions[1].body[0].kind,StmtKind::Let{value,..} if matches!(&value.kind,ExprKind::Call(name,args) if name=="empty" && args.is_empty()))
    );
    assert!(
        matches!(&p.functions[1].body[1].kind,StmtKind::Let{value,..} if matches!(&value.kind,ExprKind::Var(name) if name=="a"))
    );
}

#[test]
fn enum_variant_and_match_arms_preserve_names_order_and_exact_spans() {
    let source = "enum State {Idle,Ready,Done,} #[total] fn next(s:State)->State ensures {result != old(s)} {match s {State::Idle => {return State::Ready;}, State::Ready => {return State::Done;}, State::Done => {return State::Idle;},}}";
    let p = parse(source).unwrap();
    let e = &p.enums[0];
    assert_eq!(e.name, "State");
    assert_eq!(
        e.variants
            .iter()
            .map(|(name, fields)| (name.as_str(), fields.len()))
            .collect::<Vec<_>>(),
        [("Idle", 0), ("Ready", 0), ("Done", 0)]
    );
    let f = &p.functions[0];
    assert_eq!(f.params[0].ty, Type::Named("State".into(), vec![]));
    assert_eq!(f.ret, Type::Named("State".into(), vec![]));
    let StmtKind::Match { scrutinee, arms } = &f.body[0].kind else {
        panic!()
    };
    assert_eq!(&source[scrutinee.span.start..scrutinee.span.end], "s");
    assert_eq!(arms.len(), 3);
    for (arm, expected) in arms.iter().zip(["Idle", "Ready", "Done"]) {
        assert_eq!(arm.enum_name, "State");
        assert_eq!(arm.variant, expected);
    }
    assert_eq!(
        &source[arms[0].span.start..arms[0].span.end],
        "State::Idle => {return State::Ready;}"
    );
    let StmtKind::Return(Some(variant)) = &arms[0].body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&variant.kind,ExprKind::EnumVariant{name,type_args,variant} if type_args.is_empty() && name=="State" && variant=="Ready")
    );
    assert_eq!(
        &source[variant.span.start..variant.span.end],
        "State::Ready"
    );
    let match_text = &source[f.body[0].span.start..f.body[0].span.end];
    assert!(match_text.starts_with("match s {"));
    assert!(match_text.ends_with(",}"));
}

#[test]
fn variant_expressions_coexist_with_qualified_calls_and_contracts() {
    let source = "enum Mode {Off,On} fn f(m:Mode)->Mode requires {m==Mode::Off} ensures {result==Mode::On && old(m)!=Mode::On} {return Mode::On;}";
    let f = parse(source).unwrap().functions.remove(0);
    let ExprKind::Binary(BinOp::Eq, left, right) = &f.requires[0].kind else {
        panic!()
    };
    assert!(matches!(&left.kind,ExprKind::Var(name) if name=="m"));
    assert!(
        matches!(&right.kind,ExprKind::EnumVariant{name,type_args,variant} if type_args.is_empty() && name=="Mode" && variant=="Off")
    );
    let ExprKind::Binary(BinOp::And, left, right) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&left.kind,ExprKind::Binary(BinOp::Eq,_,v) if matches!(&v.kind,ExprKind::EnumVariant{name,type_args,variant} if type_args.is_empty() && name=="Mode" && variant=="On"))
    );
    assert!(
        matches!(&right.kind,ExprKind::Binary(BinOp::Ne,old,_) if matches!(&old.kind,ExprKind::Old(_)))
    );
    assert!(matches!(ret("Mode::On()").kind,ExprKind::Call(name,_) if name=="Mode::On"));
    assert!(matches!(ret("pkg::helper(1)").kind,ExprKind::Call(name,_) if name=="pkg::helper"));
    assert!(
        matches!(ret("pkg::inner::helper(1)").kind,ExprKind::Call(name,_) if name=="pkg::inner::helper")
    );
}

#[test]
fn match_scrutinee_braces_and_nested_match_statements() {
    let source = "fn f(s:State)->i64 {match next(s) { State::Idle=>{match State::Ready {State::Ready=>{return 1;}}}, State::Ready=>{if true {return 2;}}, State::Done=>{return 3;} } return 0;}";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::Match { scrutinee, arms } = &f.body[0].kind else {
        panic!()
    };
    assert!(matches!(&scrutinee.kind,ExprKind::Call(name,_) if name=="next"));
    let StmtKind::Match {
        scrutinee,
        arms: nested,
    } = &arms[0].body[0].kind
    else {
        panic!()
    };
    assert!(
        matches!(&scrutinee.kind,ExprKind::EnumVariant{name,type_args,variant} if type_args.is_empty() && name=="State" && variant=="Ready")
    );
    assert_eq!(nested.len(), 1);
    assert!(matches!(arms[1].body[0].kind, StmtKind::If { .. }));
    assert!(matches!(f.body[1].kind, StmtKind::Return(Some(_))));
    // No implicit semicolon after a statement-level match.
    let p = parse("fn f(){match new Box{x:State::Idle}.x {State::Idle=>{return;}}}").unwrap();
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::Match{scrutinee,..} if matches!(&scrutinee.kind,ExprKind::Field(_,name) if name=="x"))
    );
}

#[test]
fn match_grammar_rejects_wildcards_literal_patterns_and_missing_punctuation() {
    for (text, token, message) in [
        ("match s {_ => {}}", "=>", "expected `::`"),
        ("match s {Idle => {}}", "=>", "expected `::`"),
        (
            "match s {State::Idle(1)=>{}}",
            "1",
            "expected an identifier",
        ),
        ("match s {State::Idle = > {}}", "=", "expected `=>`"),
        ("match s {State::Idle -> {}}", "->", "expected `=>`"),
        ("match s {State::Idle => 1}", "1", "expected `{`"),
        (
            "match s {State::Idle => {} State::Ready => {}}",
            "State",
            "expected `,`",
        ),
        (
            "match s {State::Idle => {},,}",
            ",",
            "expected an identifier",
        ),
        ("match s {::Idle => {}}", "::", "expected an identifier"),
        ("match s {State:: => {}}", "=>", "expected an identifier"),
        ("match s {State::inner::Idle => {}}", "::", "expected `=>`"),
        ("return match s {};", "match", "expected an expression"),
        (
            "return State::inner::Idle;",
            ";",
            "expected Enum::Variant or qualified call",
        ),
    ] {
        let source = format!("fn f() {{{text}}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }
}

#[test]
fn duplicate_variants_and_exhaustiveness_are_semantic_not_syntactic() {
    let source = "enum State{Idle,Payload(i64),Duplicate,Duplicate} fn f(s:State) { match s {} match s {State::Idle=>{}, State::Idle=>{}, Other::Foreign=>{},} }";
    let p = parse(source).unwrap();
    assert_eq!(p.enums[0].variants[1], ("Payload".into(), vec![Type::I64]));
    assert_eq!(p.enums[0].variants[2].0, p.enums[0].variants[3].0);
    assert!(matches!(&p.functions[0].body[0].kind,StmtKind::Match{arms,..} if arms.is_empty()));
    let StmtKind::Match { arms, .. } = &p.functions[0].body[1].kind else {
        panic!()
    };
    assert_eq!(arms[0].variant, arms[1].variant);
    assert_eq!(arms[2].enum_name, "Other");
    // All of these are deliberately rejected by semantic checking.
}

#[test]
fn match_keyword_is_reserved_but_prefixes_remain_ordinary() {
    for source in [
        "fn match() {}",
        "fn f(match:i64) {}",
        "fn f<match>() {}",
        "struct match {}",
        "struct S { match:i64 }",
        "enum State {match}",
        "fn f() {let match=0;}",
        "fn f() {return State::match;}",
        "fn f() {match s {match::Idle => {}}}",
    ] {
        let err = parse(source).expect_err(source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], "match");
    }
    let p =
        parse("enum matcher {match_ready} fn match_fn()->matcher {return matcher::match_ready;}")
            .unwrap();
    assert_eq!(p.enums[0].name, "matcher");
    assert_eq!(p.functions[0].name, "match_fn");
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::Return(Some(Expr{kind:ExprKind::EnumVariant{name,type_args,variant},..})) if type_args.is_empty() && name=="matcher" && variant=="match_ready")
    );
}

#[test]
fn empty_parenthesized_enum_payload_is_not_silently_admitted_as_unit() {
    let source = "enum State { Idle() }";
    let err = parse(source).unwrap_err().remove(0);
    assert_eq!(&source[err.span.start..err.span.end], ")");
    assert_eq!(
        err.message,
        "empty enum payload; omit parentheses for a unit variant"
    );
    assert!(parse("enum State { Idle }").is_ok());
    let p = parse("enum State { Payload(()) }").unwrap();
    // An explicitly unit-valued payload is still a nonempty payload and
    // remains distinct from the unit enum variant; MIR disallows this type.
    assert_eq!(p.enums[0].variants[0].1, vec![Type::Unit]);
}

#[test]
fn payload_sum_constructor_and_match_bindings_preserve_declaration_and_source_order() {
    let source = "enum Reply {Fail(u8),Ok(i64,bool),Empty} #[total] fn reply(x:Reply)->i64 {match x {Reply::Fail(code)=>{return cast::<i64>(code);}, Reply::Ok(value, accepted,)=>{if accepted {return value;} return 0;}, Reply::Empty=>{return 0;},}} fn main()->i64 {return reply(Reply::Ok(5,true));}";
    let p = parse(source).unwrap();
    assert_eq!(
        p.enums[0].variants,
        vec![
            ("Fail".into(), vec![Type::U8]),
            ("Ok".into(), vec![Type::I64, Type::Bool]),
            ("Empty".into(), vec![]),
        ]
    );
    let arm_owner = &p.functions[0];
    let StmtKind::Match { scrutinee, arms } = &arm_owner.body[0].kind else {
        panic!()
    };
    assert!(matches!(scrutinee.kind,ExprKind::Var(ref n) if n=="x"));
    assert_eq!(arms[0].bindings, ["code"]);
    assert_eq!(arms[1].bindings, ["value", "accepted"]);
    assert!(arms[2].bindings.is_empty());
    assert_eq!(
        &source[arms[1].span.start..arms[1].span.end],
        "Reply::Ok(value, accepted,)=>{if accepted {return value;} return 0;}"
    );
    let StmtKind::Return(Some(e)) = &p.functions[1].body[0].kind else {
        panic!()
    };
    let ExprKind::Call(name, args) = &e.kind else {
        panic!()
    };
    assert_eq!(name, "reply");
    assert!(
        matches!(&args[0].kind,ExprKind::Call(n,a) if n=="Reply::Ok" && a.len()==2 && a[0].kind==ExprKind::Int(5) && a[1].kind==ExprKind::Bool(true))
    );
    assert_eq!(
        &source[args[0].span.start..args[0].span.end],
        "Reply::Ok(5,true)"
    );
}

#[test]
fn variant_predicate_and_payload_contract_access_have_distinct_ast_and_spans() {
    let source = "enum Maybe {None, Some(i64)} fn wrap(x:i64)->Maybe ensures {is_variant(result, Maybe::Some) && payload(result, Maybe::Some, 0) == old(x)} {return Maybe::Some(x);}";
    let f = parse(source).unwrap().functions.remove(0);
    let ExprKind::Binary(BinOp::And, left, right) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::IsVariant {
        value,
        enum_name,
        type_args,
        variant,
    } = &left.kind
    else {
        panic!()
    };
    assert_eq!(value.kind, ExprKind::Result);
    assert!(type_args.is_empty());
    assert_eq!(enum_name, "Maybe");
    assert_eq!(variant, "Some");
    assert_eq!(
        &source[left.span.start..left.span.end],
        "is_variant(result, Maybe::Some)"
    );
    let ExprKind::Binary(BinOp::Eq, left, right) = &right.kind else {
        panic!()
    };
    let ExprKind::Payload {
        value,
        enum_name,
        type_args,
        variant,
        index,
    } = &left.kind
    else {
        panic!()
    };
    assert_eq!(value.kind, ExprKind::Result);
    assert!(type_args.is_empty());
    assert_eq!(enum_name, "Maybe");
    assert_eq!(variant, "Some");
    assert_eq!(*index, 0);
    assert_eq!(
        &source[left.span.start..left.span.end],
        "payload(result, Maybe::Some, 0)"
    );
    assert!(matches!(right.kind, ExprKind::Old(_)));
    assert!(
        matches!(&f.body[0].kind,StmtKind::Return(Some(Expr{kind:ExprKind::Call(n,_),..})) if n=="Maybe::Some")
    );
}

#[test]
fn payload_access_and_predicate_nesting_precedence_and_exact_integer_index() {
    let e = ret(
        "!is_variant(Maybe::Some(payload(p, Maybe::Some, 1) + 1), Maybe::None) || payload(old(p), Maybe::Some, 2) > 0",
    );
    let ExprKind::Binary(BinOp::Or, left, right) = e.kind else {
        panic!()
    };
    let ExprKind::Unary(UnOp::Not, tag) = left.kind else {
        panic!()
    };
    let ExprKind::IsVariant {
        value,
        enum_name,
        type_args,
        variant,
    } = tag.kind
    else {
        panic!()
    };
    assert!(type_args.is_empty());
    assert_eq!(enum_name, "Maybe");
    assert_eq!(variant, "None");
    let ExprKind::Call(n, args) = value.kind else {
        panic!()
    };
    assert_eq!(n, "Maybe::Some");
    assert!(
        matches!(&args[0].kind,ExprKind::Binary(BinOp::Add,left,_) if matches!(&left.kind,ExprKind::Payload{index:1,..}))
    );
    let ExprKind::Binary(BinOp::Gt, payload, _) = right.kind else {
        panic!()
    };
    assert!(
        matches!(payload.kind,ExprKind::Payload{value,index:2,..} if matches!(value.kind,ExprKind::Old(_)))
    );
    // Actual range is checked against the selected variant's layout by MIR.
    let max = usize::MAX;
    let e = ret(&format!("payload(s,E::V,{max})"));
    assert!(matches!(e.kind,ExprKind::Payload{index,..} if index==max));
}

#[test]
fn malformed_payload_patterns_and_accessors_report_exact_offending_tokens() {
    for (text, token, message) in [
        (
            "match s {E::V()=>{}}",
            ")",
            "empty match payload pattern; omit parentheses for a unit variant",
        ),
        (
            "match s {E::V(_)=>{}}",
            "_",
            "wildcards are not supported in payload patterns",
        ),
        ("match s {E::V(1)=>{}}", "1", "expected an identifier"),
        ("match s {E::V(E::W)=>{}}", "::", "expected `,`"),
        ("match s {E::V(x y)=>{}}", "y", "expected `,`"),
        (
            "return payload(x, E::V, -1);",
            "-",
            "payload index must be a nonnegative integer literal",
        ),
        (
            "return payload(x, E::V, i);",
            "i",
            "payload index must be a nonnegative integer literal",
        ),
        (
            "return payload(x, E::V, true);",
            "true",
            "payload index must be a nonnegative integer literal",
        ),
        (
            "return payload(x, E::V, 9999999999999999999999999999999999);",
            "9999999999999999999999999999999999",
            "payload index too large",
        ),
        ("return payload(x, E::V, 1+2);", "+", "expected `)`"),
        ("return payload(x, E::V, 0,);", ",", "expected `)`"),
        ("return payload(x, E::V);", ")", "expected `,`"),
        ("return payload(x, V, 0);", ",", "expected `::`"),
        ("return payload(x, E::V::W, 0);", "::", "expected `,`"),
        ("return is_variant(x, E::V());", "(", "expected `)`"),
        ("return is_variant(x, E::V,);", ",", "expected `)`"),
        ("return is_variant(x);", ")", "expected `,`"),
        ("return is_variant(x, E::);", ")", "expected an identifier"),
    ] {
        let source = format!("fn f() {{{text}}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }
}

#[test]
fn sum_accessors_are_reserved_and_duplicate_payload_bindings_are_semantic_errors() {
    for name in ["payload", "is_variant"] {
        for source in [
            format!("fn {name}() {{}}"),
            format!("fn f({name}:i64) {{}}"),
            format!("fn f<{name}>() {{}}"),
            format!("enum E {{{name}}}"),
            format!("fn f() {{let {name}=0;}}"),
            format!("fn f() {{match e {{E::V({name})=>{{}}}}}}"),
        ] {
            let err = parse(&source).expect_err(&source).remove(0);
            assert_eq!(&source[err.span.start..err.span.end], name);
        }
        let source = format!("fn {name}_helper() {{return {name}_local;}}");
        assert!(parse(&source).is_ok());
    }
    // Duplicate names and wrong payload arity survive syntax for accurate MIR
    // diagnostics instead of being silently dropped or deduplicated.
    let f = parse("fn f(){match s {E::V(x,x)=>{}, E::Unit(y)=>{}}}")
        .unwrap()
        .functions
        .remove(0);
    let StmtKind::Match { arms, .. } = &f.body[0].kind else {
        panic!()
    };
    assert_eq!(arms[0].bindings, ["x", "x"]);
    assert_eq!(arms[1].bindings, ["y"]);
}

#[test]
fn sum_accessor_names_remain_contextual_record_fields_for_source_compatibility() {
    let source = "struct Legacy {payload:i64,is_variant:bool} fn f(p:Legacy)->i64 {let q=new Legacy {is_variant:p.is_variant,payload:p.payload}; if q.is_variant {return q.payload;} return 0;}";
    let p = parse(source).unwrap();
    let fields = &p.structs[0].fields;
    assert_eq!(
        fields.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
        ["payload", "is_variant"]
    );
    let StmtKind::Let { value, .. } = &p.functions[0].body[0].kind else {
        panic!()
    };
    let ExprKind::Record { fields, .. } = &value.kind else {
        panic!()
    };
    assert_eq!(
        fields
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["is_variant", "payload"]
    );
    assert!(matches!(&fields[0].1.kind,ExprKind::Field(_,name) if name=="is_variant"));
    assert!(matches!(&fields[1].1.kind,ExprKind::Field(_,name) if name=="payload"));
    let StmtKind::If {
        condition,
        then_body,
        ..
    } = &p.functions[0].body[1].kind
    else {
        panic!()
    };
    assert!(matches!(&condition.kind,ExprKind::Field(_,name) if name=="is_variant"));
    let StmtKind::Return(Some(e)) = &then_body[0].kind else {
        panic!()
    };
    assert!(matches!(&e.kind,ExprKind::Field(_,name) if name=="payload"));
    assert_eq!(&source[e.span.start..e.span.end], "q.payload");

    assert!(matches!(
        ret("payload(x,E::V,0)").kind,
        ExprKind::Payload { .. }
    ));
    assert!(matches!(
        ret("is_variant(x,E::V)").kind,
        ExprKind::IsVariant { .. }
    ));
    for source in [
        "fn payload() {}",
        "fn is_variant() {}",
        "fn f(payload:i64) {}",
        "fn f(){return p.payload();}",
        "fn f(){return p.is_variant();}",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
}

#[test]
fn explicit_generic_record_constructor_types_order_and_spans() {
    let source = "struct Pair<A,B> { left:A, right:B } fn f(p:Pair<i8,bool>)->Pair<i8,bool> ensures {result.left==old(p).left} {return new Pair<i8,bool> {right:p.right,left:p.left};}";
    let p = parse(source).unwrap();
    let template = &p.structs[0];
    assert_eq!(template.generics, ["A", "B"]);
    assert_eq!(template.fields[0].ty, Type::Named("A".into(), vec![]));
    assert_eq!(template.fields[1].ty, Type::Named("B".into(), vec![]));
    let f = &p.functions[0];
    let expected = Type::Named("Pair".into(), vec![Type::I8, Type::Bool]);
    assert_eq!(f.params[0].ty, expected);
    assert_eq!(f.ret, expected);
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::Record {
        name,
        type_args,
        fields,
    } = &e.kind
    else {
        panic!()
    };
    assert_eq!(name, "Pair");
    assert_eq!(type_args, &[Type::I8, Type::Bool]);
    assert_eq!(
        fields.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        ["right", "left"]
    );
    assert_eq!(
        &source[e.span.start..e.span.end],
        "new Pair<i8,bool> {right:p.right,left:p.left}"
    );
    assert_eq!(
        &source[fields[0].1.span.start..fields[0].1.span.end],
        "p.right"
    );
}

#[test]
fn generic_record_constructor_supports_every_scalar_type_and_preserves_ordinary_new() {
    for (spelling, expected) in integer_type_tokens()
        .into_iter()
        .chain([("bool", Type::Bool)])
    {
        let e = ret(&format!("new Box<{spelling},>{{value:0}}.value"));
        let ExprKind::Field(base, name) = e.kind else {
            panic!()
        };
        assert_eq!(name, "value");
        let ExprKind::Record {
            name, type_args, ..
        } = base.kind
        else {
            panic!()
        };
        assert_eq!(name, "Box");
        assert_eq!(type_args, vec![expected]);
    }
    let e = ret("new Plain {x: 2}");
    assert!(
        matches!(e.kind,ExprKind::Record{name,type_args,..} if name=="Plain" && type_args.is_empty())
    );
}

#[test]
fn nested_constructor_type_args_parse_but_semantic_scalar_constraint_is_not_implied() {
    let e = ret("new Box<Pair<i64,bool>> {value:0}");
    let ExprKind::Record { type_args, .. } = e.kind else {
        panic!()
    };
    assert_eq!(
        type_args,
        vec![Type::Named("Pair".into(), vec![Type::I64, Type::Bool])]
    );
    let e = ret("new Box<&[u8;2]> {value:0}");
    let ExprKind::Record { type_args, .. } = e.kind else {
        panic!()
    };
    assert_eq!(
        type_args,
        vec![Type::Ref {
            mutable: false,
            inner: Box::new(Type::Array(Box::new(Type::U8), 2))
        }]
    );
    // Missing args on a generic template and args on a plain declaration are
    // resolved/rejected by MIR, not silently inferred by the parser.
    let p=parse("struct Box<T>{value:T} struct Plain{x:i64} fn f(){let x=new Box {value:1}; let y=new Plain<i64>{x:2};}").unwrap();
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::Let{value,..} if matches!(&value.kind,ExprKind::Record{type_args,..} if type_args.is_empty()))
    );
    assert!(
        matches!(&p.functions[0].body[1].kind,StmtKind::Let{value,..} if matches!(&value.kind,ExprKind::Record{type_args,..} if type_args == &[Type::I64]))
    );
}

#[test]
fn malformed_generic_constructor_arguments_fail_at_precise_tokens() {
    for (text, token, message) in [
        ("new Box<> {value:0}", ">", "empty type argument list"),
        ("new Box<,i8> {value:0}", ",", "expected an identifier"),
        (
            "new Pair<i8,,bool> {left:0,right:true}",
            ",",
            "expected an identifier",
        ),
        (
            "new Pair<i8 bool> {left:0,right:true}",
            "bool",
            "expected `,`",
        ),
        ("new Box<i8 {value:0}", "{", "expected `,`"),
        ("new Box<i8>> {value:0}", ">", "expected `{`"),
        ("new Box<i8>(0)", "(", "expected `{`"),
        ("new Box::<i8> {value:0}", "::", "expected `{`"),
        ("new Box<1> {value:0}", "1", "expected an identifier"),
    ] {
        let source = format!("fn f() {{return {text};}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }
}

#[test]
fn generated_nominal_prefix_is_lexically_reserved_in_all_source_positions() {
    let reserved = "__rable_mono_3_Box_i64";
    for source in [
        format!("fn {reserved}() {{}}"),
        format!("fn f({reserved}:i64) {{}}"),
        format!("struct {reserved} {{}}"),
        format!("struct S {{{reserved}:i64}}"),
        format!("struct S<{reserved}> {{x:i64}}"),
        format!("enum E {{{reserved}}}"),
        format!("fn f(x:{reserved}) {{}}"),
        format!("fn f() {{let {reserved}=0;}}"),
        format!("fn f() {{return new {reserved} {{}};}}"),
        format!("fn f() {{return new S {{{reserved}:0}};}}"),
        format!("fn f() {{return p.{reserved};}}"),
        format!("fn f() {{return pkg::{reserved}(0);}}"),
        format!("fn f(x:pkg::{reserved}) {{}}"),
        format!("fn f() {{return new Box<{reserved}> {{value:0}};}}"),
        format!("fn f() {{return cast::<{reserved}>(0);}}"),
        format!("fn f() ensures {{true || {reserved}}} {{}}"),
        format!("#[{reserved}] fn f() {{}}"),
    ] {
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], reserved, "{source}");
        assert!(err.message.contains("reserved for generated types"));
    }
    assert!(parse("fn __rable_mono_() {}").is_err());
    // Prefix restriction applies to source words, not skipped comments, and
    // does not reserve unrelated names containing that substring.
    assert!(parse("/* __rable_mono_X */ fn prefix__rable_mono_X() {} // __rable_mono_Y").is_ok());
    assert!(parse("fn __rable_mono() {}").is_ok());
}

#[test]
fn no_main_modules_preserve_named_entry_annotations_and_contracts() {
    let source = "#[verified] #[total] fn twice(x:i64)->i64 requires {x<=100} ensures {result==2*x} {return x*2;} #[total] #[verified] fn boot_main()->i64 ensures {result==42} {return twice(21);}";
    let program = parse(source).unwrap();
    assert_eq!(program.functions.len(), 2);
    assert!(program.functions.iter().all(|f| f.name != "main"));
    let entry = &program.functions[1];
    assert_eq!(entry.name, "boot_main");
    assert!(entry.verified && entry.total);
    assert!(entry.params.is_empty());
    assert_eq!(entry.ret, Type::I64);
    assert!(entry.requires.is_empty());
    assert_eq!(entry.ensures.len(), 1);
    let StmtKind::Return(Some(e)) = &entry.body[0].kind else {
        panic!("expected return")
    };
    assert!(
        matches!(&e.kind, ExprKind::Call(name,args) if name=="twice" && args[0].kind==ExprKind::Int(21))
    );
}

#[test]
fn entry_eligibility_is_not_a_source_grammar_restriction() {
    // All four functions are structurally valid. Which one may be exported
    // as a freestanding entry is checked by the target, not by the parser.
    let p = parse("fn ordinary() {} #[verified] fn non_total() {} #[verified] #[total] fn parameterized(x:bool)->bool {return x;} #[verified] #[total] fn conditional()->i64 requires {1==1} {return 1;}").unwrap();
    assert!(!p.functions[0].verified);
    assert!(!p.functions[1].total);
    assert_eq!(p.functions[2].params.len(), 1);
    assert!(matches!(
        p.functions[3].requires[0].kind,
        ExprKind::Binary(BinOp::Eq, _, _)
    ));
}

#[test]
fn explicit_generic_call_types_arguments_and_spans() {
    let source =
        "#[total] fn identity<T>(x:T)->T {return x;} fn f(x:i16)->i16 {return identity::<i16>(x);}";
    let program = parse(source).unwrap();
    let generic = &program.functions[0];
    assert_eq!(generic.generics, ["T"]);
    assert_eq!(generic.params[0].ty, Type::Named("T".into(), vec![]));
    assert_eq!(generic.ret, Type::Named("T".into(), vec![]));
    let StmtKind::Return(Some(e)) = &program.functions[1].body[0].kind else {
        panic!("expected return")
    };
    let ExprKind::GenericCall {
        name,
        type_args,
        args,
    } = &e.kind
    else {
        panic!("expected explicit generic call")
    };
    assert_eq!(name, "identity");
    assert_eq!(type_args, &[Type::I16]);
    assert_eq!(args[0].kind, ExprKind::Var("x".into()));
    assert_eq!(&source[e.span.start..e.span.end], "identity::<i16>(x)");
    assert_eq!(&source[args[0].span.start..args[0].span.end], "x");
}

#[test]
fn generic_calls_preserve_bound_type_parameters_and_argument_order() {
    let source = "struct Box<T>{value:T} #[total] fn make<T>(x:T)->Box<T> {return new Box<T> {value:identity::<T>(x)};} #[total] fn swap<A,B>(x:A,y:B)->Pair<B,A> {return make_pair::<B,A>(y,x);}";
    let p = parse(source).unwrap();
    let StmtKind::Return(Some(value)) = &p.functions[0].body[0].kind else {
        panic!("expected return")
    };
    let ExprKind::Record {
        type_args, fields, ..
    } = &value.kind
    else {
        panic!("expected constructor")
    };
    assert_eq!(type_args, &[Type::Named("T".into(), vec![])]);
    assert!(
        matches!(&fields[0].1.kind,ExprKind::GenericCall{name,type_args,args}
            if name=="identity" && type_args==&[Type::Named("T".into(),vec![])] && args[0].kind==ExprKind::Var("x".into()))
    );
    let StmtKind::Return(Some(value)) = &p.functions[1].body[0].kind else {
        panic!("expected return")
    };
    let ExprKind::GenericCall {
        type_args, args, ..
    } = &value.kind
    else {
        panic!("expected generic call")
    };
    assert_eq!(
        type_args,
        &[
            Type::Named("B".into(), vec![]),
            Type::Named("A".into(), vec![])
        ]
    );
    assert_eq!(
        args.iter().map(|e| e.kind.clone()).collect::<Vec<_>>(),
        [ExprKind::Var("y".into()), ExprKind::Var("x".into())]
    );
}

#[test]
fn generic_call_atom_composes_with_postfix_precedence_and_existing_paths() {
    let e = ret("make::<i16,bool>(1,true).field + identity::<i16>(4) * 2");
    let ExprKind::Binary(BinOp::Add, left, right) = e.kind else {
        panic!()
    };
    let ExprKind::Field(base, name) = left.kind else {
        panic!()
    };
    assert_eq!(name, "field");
    assert!(
        matches!(base.kind,ExprKind::GenericCall{name,type_args,args} if name=="make" && type_args==[Type::I16,Type::Bool] && args.len()==2)
    );
    assert!(
        matches!(right.kind,ExprKind::Binary(BinOp::Mul,call,_) if matches!(&call.kind,ExprKind::GenericCall{name,..} if name=="identity"))
    );
    assert!(matches!(ret("pkg::helper(1)").kind,ExprKind::Call(name,_) if name=="pkg::helper"));
    assert!(matches!(ret("Enum::Some(1)").kind,ExprKind::Call(name,_) if name=="Enum::Some"));
    assert!(
        matches!(ret("Enum::None").kind,ExprKind::EnumVariant{name,type_args,variant} if type_args.is_empty() && name=="Enum" && variant=="None")
    );
    assert!(matches!(ret("identity(1)").kind,ExprKind::Call(name,_) if name=="identity"));
    assert!(
        matches!(ret("empty::<u8,>()").kind,ExprKind::GenericCall{name,type_args,args} if name=="empty" && type_args==[Type::U8] && args.is_empty())
    );
}

#[test]
fn generic_arguments_parse_types_without_implying_semantic_admission() {
    let e = ret("f::<Box<i64>,&[u8;2],()>(1)");
    let ExprKind::GenericCall { type_args, .. } = e.kind else {
        panic!()
    };
    assert_eq!(
        type_args,
        vec![
            Type::Named("Box".into(), vec![Type::I64]),
            Type::Ref {
                mutable: false,
                inner: Box::new(Type::Array(Box::new(Type::U8), 2))
            },
            Type::Unit,
        ]
    );
    // Nested/aggregate args, unknown type names, generic call contract use and
    // missing/inapplicable args are semantic errors, never inferred at parsing.
    let p =
        parse("fn f()->i64 ensures {identity::<Unknown>(result)==result} {return identity(0);}")
            .unwrap();
    assert!(
        matches!(&p.functions[0].ensures[0].kind,ExprKind::Binary(BinOp::Eq,left,_) if matches!(&left.kind,ExprKind::GenericCall{type_args,..} if type_args==&[Type::Named("Unknown".into(),vec![])]))
    );
    assert!(
        matches!(&p.functions[0].body[0].kind,StmtKind::Return(Some(Expr{kind:ExprKind::Call(n,_),..})) if n=="identity")
    );
}

#[test]
fn malformed_generic_calls_fail_at_the_offending_token() {
    for (text, token, message) in [
        ("f::<>(0)", ">", "empty type argument list"),
        ("f::<,i8>(0)", ",", "expected an identifier"),
        ("f::<i8,,bool>(0)", ",", "expected an identifier"),
        ("f::<i8 bool>(0)", "bool", "expected `,`"),
        ("f::<i8(0)", "(", "expected `,`"),
        ("f::<i8>> (0)", ">", "expected `(`"),
        ("f::<i8>0", "0", "expected `(`"),
        ("f::<i8>::(0)", "(", "expected an identifier"),
        (
            "pkg::f::<i8>(0)",
            "<",
            "generic call requires a direct function name",
        ),
        ("f::(0)", "(", "expected an identifier"),
        ("f<i8>(0)", "i8", "expected an expression"),
        ("f::<i8>(0,,1)", ",", "expected an expression"),
    ] {
        let source = format!("fn f() {{return {text};}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }
}

#[test]
fn generated_nominal_prefix_is_rejected_in_generic_function_calls_and_types() {
    let name = "__rable_mono_fn_8_identity_i16";
    for source in [
        format!("fn f() {{return {name}::<i16>(1);}}"),
        format!("fn f() {{return identity::<{name}>(1);}}"),
        format!("fn f<{name}>(x:i16) {{return;}}"),
    ] {
        let error = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[error.span.start..error.span.end], name);
        assert!(error.message.contains("reserved for generated types"));
    }
}

#[test]
fn lexical_slice_borrows_preserve_mutability_types_and_byte_spans() {
    let source = "fn f(mut data:[i64;4],lo:u64,hi:u64) {let s:&[i64]=&data[lo+1..hi-1]; let t:&mut [i64]=&mut data[1..3]; let whole=&data;}";
    let f = parse(source).unwrap().functions.remove(0);
    for (stmt, mutable) in f.body[..2].iter().zip([false, true]) {
        let StmtKind::Let {
            ty:
                Some(Type::Ref {
                    mutable: annotation,
                    inner,
                }),
            value,
            ..
        } = &stmt.kind
        else {
            panic!("expected annotated slice declaration")
        };
        assert_eq!(*annotation, mutable);
        assert_eq!(inner.as_ref(), &Type::Slice(Box::new(Type::I64)));
        let ExprKind::Borrow {
            mutable: borrow,
            expr,
        } = &value.kind
        else {
            panic!("expected borrow")
        };
        assert_eq!(*borrow, mutable);
        let ExprKind::RangeIndex { base, start, end } = &expr.kind else {
            panic!("expected range operand")
        };
        assert_eq!(base.kind, ExprKind::Var("data".into()));
        let span = &source[expr.span.start..expr.span.end];
        if mutable {
            assert_eq!(span, "data[1..3]");
            assert_eq!(&source[value.span.start..value.span.end], "&mut data[1..3]");
            assert_eq!(start.kind, ExprKind::Int(1));
            assert_eq!(end.kind, ExprKind::Int(3));
        } else {
            assert_eq!(span, "data[lo+1..hi-1]");
            assert_eq!(
                &source[value.span.start..value.span.end],
                "&data[lo+1..hi-1]"
            );
            assert!(matches!(start.kind, ExprKind::Binary(BinOp::Add, _, _)));
            assert!(matches!(end.kind, ExprKind::Binary(BinOp::Sub, _, _)));
            assert_eq!(&source[start.span.start..start.span.end], "lo+1");
            assert_eq!(&source[end.span.start..end.span.end], "hi-1");
        }
    }
    assert!(
        matches!(&f.body[2].kind,StmtKind::Let{value,..} if matches!(&value.kind,ExprKind::Borrow{expr,..} if expr.kind==ExprKind::Var("data".into())))
    );
}

#[test]
fn range_postfix_precedence_and_independent_endpoint_expressions() {
    let e = ret("&mut data[cast::<u64>(lo)..get_end()][0]");
    let ExprKind::Borrow {
        mutable: true,
        expr,
    } = e.kind
    else {
        panic!("expected mutable borrow")
    };
    let ExprKind::Index(slice, index) = expr.kind else {
        panic!("expected further indexed postfix")
    };
    assert_eq!(index.kind, ExprKind::Int(0));
    let ExprKind::RangeIndex { base, start, end } = slice.kind else {
        panic!("expected range")
    };
    assert_eq!(base.kind, ExprKind::Var("data".into()));
    assert!(matches!(
        start.kind,
        ExprKind::Cast {
            target: Type::U64,
            ..
        }
    ));
    assert!(matches!(end.kind,ExprKind::Call(name,args) if name=="get_end" && args.is_empty()));

    let e = ret("data[lo + 1..hi * 2].len() + 1");
    assert!(
        matches!(e.kind,ExprKind::Binary(BinOp::Add,left,_) if matches!(&left.kind,ExprKind::Len(range) if matches!(&range.kind,ExprKind::RangeIndex{start,end,..} if matches!(start.kind,ExprKind::Binary(BinOp::Add,_,_)) && matches!(end.kind,ExprKind::Binary(BinOp::Mul,_,_)))))
    );
    // The parser represents these postfix combinations outside a lexical
    // slice borrow as well; unsupported semantic uses are rejected by MIR.
}

#[test]
fn ordinary_indices_array_literals_and_quantified_ranges_are_unchanged() {
    let e = ret("a[i+1]");
    assert!(
        matches!(e.kind,ExprKind::Index(_,idx) if matches!(idx.kind,ExprKind::Binary(BinOp::Add,_,_)))
    );
    assert!(matches!(ret("[1,2,3]").kind,ExprKind::Array(values) if values.len()==3));

    let p =
        parse("fn f(s:&[i64]) ensures {forall i:u64 in 0..s.len() {s[i] >= 0}} {return;}").unwrap();
    let ExprKind::Quantifier {
        lower, upper, body, ..
    } = &p.functions[0].ensures[0].kind
    else {
        panic!()
    };
    assert_eq!(lower.kind, ExprKind::Int(0));
    assert!(matches!(upper.kind, ExprKind::Len(_)));
    assert!(
        matches!(&body.kind,ExprKind::Binary(BinOp::Ge,left,_) if matches!(left.kind,ExprKind::Index(_,_)))
    );
}

#[test]
fn slice_range_requires_two_explicit_half_open_endpoints() {
    for (text, token, message) in [
        ("data[..3]", "..", "slice range requires a start expression"),
        ("data[..]", "..", "slice range requires a start expression"),
        ("data[1..]", "]", "slice range requires an end expression"),
        (
            "data[1..=3]",
            "=",
            "inclusive slice ranges are not supported",
        ),
        ("data[1..2..3]", "..", "expected `]`"),
        ("data[1...3]", ".", "expected an expression"),
        ("data[1..2,3]", ",", "expected `]`"),
        ("data[1..2", ";", "expected `]`"),
        ("0..2", "..", "expected `;`"),
        ("[0..2]", "..", "expected `,`"),
        ("data[(1..2)]", "..", "expected `)`"),
    ] {
        let source = format!("fn f() {{return {text};}}");
        let err = parse(&source).expect_err(&source).remove(0);
        assert_eq!(&source[err.span.start..err.span.end], token, "{source}");
        assert_eq!(err.message, message, "{source}");
    }

    // Equal endpoints and invalid numeric intervals are both structurally
    // meaningful: the verifier, not syntax, checks their concrete domain.
    let e = ret("data[2..2]");
    assert!(
        matches!(e.kind,ExprKind::RangeIndex{start,end,..} if start.kind==ExprKind::Int(2) && end.kind==ExprKind::Int(2))
    );
    assert!(matches!(
        ret("data[3..1]").kind,
        ExprKind::RangeIndex { .. }
    ));
}

#[test]
fn shared_array_reference_parameter_dereference_contract_and_forwarding_parse() {
    let source = "#[total] fn read(r:&[i64;4],i:u64)->i64 requires {i<(*r).len()} ensures {result==old(*r)[i]} {return (*r)[i];} #[total] fn forward(r:&[i64;4])->i64 {return read(r,2);}";
    let p = parse(source).unwrap();
    let f = &p.functions[0];
    assert_eq!(
        f.params[0].ty,
        Type::Ref {
            mutable: false,
            inner: Box::new(Type::Array(Box::new(Type::I64), 4))
        }
    );
    let ExprKind::Binary(BinOp::Lt, _, len) = &f.requires[0].kind else {
        panic!()
    };
    assert!(matches!(&len.kind,ExprKind::Len(base) if matches!(base.kind,ExprKind::Deref(_))));
    let ExprKind::Binary(BinOp::Eq, _, old_index) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Index(old, idx) = &old_index.kind else {
        panic!()
    };
    assert_eq!(idx.kind, ExprKind::Var("i".into()));
    assert!(
        matches!(&old.kind,ExprKind::Old(operand) if matches!(operand.kind,ExprKind::Deref(_)))
    );
    assert_eq!(
        &source[old_index.span.start..old_index.span.end],
        "old(*r)[i]"
    );
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    assert!(matches!(&e.kind,ExprKind::Index(base,_) if matches!(base.kind,ExprKind::Deref(_))));
    assert_eq!(&source[e.span.start..e.span.end], "(*r)[i]");
    let StmtKind::Return(Some(e)) = &p.functions[1].body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind,ExprKind::Call(name,args) if name=="read" && args[0].kind==ExprKind::Var("r".into()))
    );
}

#[test]
fn shared_array_reference_direct_and_lexical_call_forms_are_distinct_ast() {
    let source = "fn main()->i64 {let data:[i64;4]=[1,2,3,4]; let r=&data; let first=read(&data); return first+read_pair(r,r);}";
    let p = parse(source).unwrap();
    let f = &p.functions[0];
    let StmtKind::Let { value, .. } = &f.body[1].kind else {
        panic!()
    };
    assert!(
        matches!(&value.kind,ExprKind::Borrow{mutable:false,expr} if expr.kind==ExprKind::Var("data".into()))
    );
    let StmtKind::Let { value, .. } = &f.body[2].kind else {
        panic!()
    };
    let ExprKind::Call(name, args) = &value.kind else {
        panic!()
    };
    assert_eq!(name, "read");
    assert!(
        matches!(&args[0].kind,ExprKind::Borrow{mutable:false,expr} if expr.kind==ExprKind::Var("data".into()))
    );
    assert_eq!(&source[args[0].span.start..args[0].span.end], "&data");
    let StmtKind::Return(Some(e)) = &f.body[3].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Add, _, pair) = &e.kind else {
        panic!()
    };
    assert!(
        matches!(&pair.kind,ExprKind::Call(name,args) if name=="read_pair" && args.len()==2 && args[0].kind==ExprKind::Var("r".into()) && args[1].kind==ExprKind::Var("r".into()))
    );
}

#[test]
fn exclusive_reference_parameter_write_and_old_projection_use_existing_ast() {
    let source = "#[total] fn set(r:&mut [i64;4],i:u64,v:i64) requires {i<4} ensures {(*r)[i]==v} ensures {forall j:u64 in 0..4 {j==i || (*r)[j]==old(*r)[j]}} {(*r)[i]=v; return;}";
    let f = parse(source).unwrap().functions.remove(0);
    assert!(!f.params[0].mutable);
    assert_eq!(
        f.params[0].ty,
        Type::Ref {
            mutable: true,
            inner: Box::new(Type::Array(Box::new(Type::I64), 4))
        }
    );
    let StmtKind::Assign { target, value } = &f.body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&target.kind,ExprKind::Index(base,idx) if matches!(base.kind,ExprKind::Deref(_)) && idx.kind==ExprKind::Var("i".into()))
    );
    assert_eq!(value.kind, ExprKind::Var("v".into()));
    assert_eq!(&source[target.span.start..target.span.end], "(*r)[i]");
    assert!(
        matches!(&f.ensures[0].kind,ExprKind::Binary(BinOp::Eq,left,_) if matches!(&left.kind,ExprKind::Index(base,_) if matches!(base.kind,ExprKind::Deref(_))))
    );
    let ExprKind::Quantifier { body, .. } = &f.ensures[1].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Or, _, right) = &body.kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, _, old_index) = &right.kind else {
        panic!()
    };
    assert!(
        matches!(&old_index.kind,ExprKind::Index(base,_) if matches!(&base.kind,ExprKind::Old(operand) if matches!(operand.kind,ExprKind::Deref(_))))
    );
}

#[test]
fn mutable_borrow_and_value_arguments_preserve_lexical_order_in_nested_calls() {
    let a = ret("combine(data[0], &mut data)");
    let ExprKind::Call(name, args) = a.kind else {
        panic!()
    };
    assert_eq!(name, "combine");
    assert!(matches!(args[0].kind, ExprKind::Index(_, _)));
    assert!(
        matches!(&args[1].kind,ExprKind::Borrow{mutable:true,expr} if expr.kind==ExprKind::Var("data".into()))
    );

    let b = ret("combine(data, &mut data)");
    assert!(
        matches!(b.kind,ExprKind::Call(_,ref args) if args[0].kind==ExprKind::Var("data".into()) && matches!(args[1].kind,ExprKind::Borrow{mutable:true,..}))
    );

    // These parse in exactly the opposite order; the MIR must reject access
    // to the already reserved exclusive owner, not silently reorder operands.
    let c = ret("combine(&mut data, data[0])");
    assert!(
        matches!(c.kind,ExprKind::Call(_,ref args) if matches!(args[0].kind,ExprKind::Borrow{mutable:true,..}) && matches!(args[1].kind,ExprKind::Index(_,_)))
    );
    let d = ret("combine(&mut data, mutate(&mut data))");
    assert!(
        matches!(d.kind,ExprKind::Call(_,ref args) if matches!(args[0].kind,ExprKind::Borrow{mutable:true,..}) && matches!(&args[1].kind,ExprKind::Call(name,inner) if name=="mutate" && matches!(inner[0].kind,ExprKind::Borrow{mutable:true,..})))
    );
}

#[test]
fn shared_slice_parameter_uses_unsized_type_and_exact_contract_projection() {
    let source = "fn read(r:&[i16],i:u64)->i16 requires {i<(*r).len()} ensures {result==old(*r)[i]} {return (*r)[i];}";
    let f = parse(source).unwrap().functions.remove(0);
    assert_eq!(
        f.params[0].ty,
        Type::Ref {
            mutable: false,
            inner: Box::new(Type::Slice(Box::new(Type::I16)))
        }
    );
    let ExprKind::Binary(BinOp::Lt, _, len) = &f.requires[0].kind else {
        panic!()
    };
    assert!(matches!(&len.kind,ExprKind::Len(base) if matches!(base.kind,ExprKind::Deref(_))));
    assert_eq!(&source[len.span.start..len.span.end], "(*r).len()");
    let ExprKind::Binary(BinOp::Eq, _, old_index) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&old_index.kind,ExprKind::Index(base,_) if matches!(&base.kind,ExprKind::Old(operand) if matches!(operand.kind,ExprKind::Deref(_))))
    );
    assert_eq!(
        &source[old_index.span.start..old_index.span.end],
        "old(*r)[i]"
    );
}

#[test]
fn shared_range_argument_and_forwarding_preserve_argument_order() {
    let source = "fn f(r:&[i64], data:[i64;4],lo:u64,hi:u64)->i64 {return consume(r,&data[lo..hi],mutate(&mut data));}";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::Return(Some(e)) = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::Call(name, args) = &e.kind else {
        panic!()
    };
    assert_eq!(name, "consume");
    assert_eq!(args[0].kind, ExprKind::Var("r".into()));
    assert!(
        matches!(&args[1].kind,ExprKind::Borrow{mutable:false,expr} if matches!(&expr.kind,ExprKind::RangeIndex{base,start,end} if base.kind==ExprKind::Var("data".into()) && start.kind==ExprKind::Var("lo".into()) && end.kind==ExprKind::Var("hi".into())))
    );
    assert_eq!(
        &source[args[1].span.start..args[1].span.end],
        "&data[lo..hi]"
    );
    assert!(
        matches!(&args[2].kind,ExprKind::Call(name,inner) if name=="mutate" && matches!(inner[0].kind,ExprKind::Borrow{mutable:true,..}))
    );
    assert_eq!(
        &source[args[2].span.start..args[2].span.end],
        "mutate(&mut data)"
    );
}

#[test]
fn exclusive_slice_parameter_uses_immutable_binding_and_relative_write_ast() {
    let source = "fn update(r:&mut [u16],i:u64,v:u16) requires {i<(*r).len()} ensures {(*r).len()==old(*r).len()} ensures {(*r)[i]==v} ensures {forall j:u64 in 0..(*r).len() {j==i || (*r)[j]==old(*r)[j]}} {(*r)[i]=v; return;}";
    let f = parse(source).unwrap().functions.remove(0);
    assert!(!f.params[0].mutable);
    assert_eq!(
        f.params[0].ty,
        Type::Ref {
            mutable: true,
            inner: Box::new(Type::Slice(Box::new(Type::U16)))
        }
    );
    let StmtKind::Assign { target, value } = &f.body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&target.kind,ExprKind::Index(base,index) if matches!(base.kind,ExprKind::Deref(_)) && index.kind==ExprKind::Var("i".into()))
    );
    assert_eq!(value.kind, ExprKind::Var("v".into()));
    assert_eq!(&source[target.span.start..target.span.end], "(*r)[i]");
    let ExprKind::Binary(BinOp::Eq, current, old) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(matches!(&current.kind,ExprKind::Len(base) if matches!(base.kind,ExprKind::Deref(_))));
    assert!(
        matches!(&old.kind,ExprKind::Len(base) if matches!(&base.kind,ExprKind::Old(operand) if matches!(operand.kind,ExprKind::Deref(_))))
    );
    assert_eq!(&source[old.span.start..old.span.end], "old(*r).len()");
    let ExprKind::Quantifier { upper, body, .. } = &f.ensures[2].kind else {
        panic!()
    };
    assert!(matches!(upper.kind, ExprKind::Len(_)));
    assert!(
        matches!(&body.kind,ExprKind::Binary(BinOp::Or,_,right) if matches!(&right.kind,ExprKind::Binary(BinOp::Eq,_,old_index) if matches!(&old_index.kind,ExprKind::Index(base,_) if matches!(&base.kind,ExprKind::Old(operand) if matches!(operand.kind,ExprKind::Deref(_))))))
    );
}

#[test]
fn exclusive_slice_argument_and_forwarding_preserve_mutable_mode_and_order() {
    let source = "fn relay(r:&mut [i64], data:[i64;4],lo:u64,hi:u64) {mutate(r); mutate(&mut data[lo..hi]); consume(data[0],&mut data[lo..hi]);}";
    let f = parse(source).unwrap().functions.remove(0);
    let StmtKind::Expr(e) = &f.body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind,ExprKind::Call(name,args) if name=="mutate" && args[0].kind==ExprKind::Var("r".into()))
    );
    let StmtKind::Expr(e) = &f.body[1].kind else {
        panic!()
    };
    let ExprKind::Call(_, args) = &e.kind else {
        panic!()
    };
    assert!(
        matches!(&args[0].kind,ExprKind::Borrow{mutable:true,expr} if matches!(&expr.kind,ExprKind::RangeIndex{base,start,end} if base.kind==ExprKind::Var("data".into()) && start.kind==ExprKind::Var("lo".into()) && end.kind==ExprKind::Var("hi".into())))
    );
    assert_eq!(
        &source[args[0].span.start..args[0].span.end],
        "&mut data[lo..hi]"
    );
    let StmtKind::Expr(e) = &f.body[2].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind,ExprKind::Call(_,args) if matches!(args[0].kind,ExprKind::Index(_,_)) && matches!(args[1].kind,ExprKind::Borrow{mutable:true,..}))
    );
}

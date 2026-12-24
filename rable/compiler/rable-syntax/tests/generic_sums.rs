use rable_syntax::{BinOp, ExprKind, StmtKind, Type, parse, parse_module};

#[test]
fn explicit_generic_unit_payload_and_call_paths_remain_distinct() {
    let source = r#"
enum Option<T> { None, Some(T) }
enum Result<T,E> { Ok(T), Err(E) }
fn none()->Option<i64> {return Option::<i64>::None;}
fn some()->Option<i64> {return Option::<i64>::Some(identity::<i64>(1));}
fn err()->Result<i64,bool> {return Result::<i64,bool>::Err(false);}
fn ordinary()->State {return State::Ready;}
fn old_payload()->Maybe {return Maybe::Some(1);}
"#;
    let p = parse(source).unwrap();
    assert_eq!(p.enums[0].generics, ["T"]);
    assert_eq!(p.enums[0].variants[1].1, [Type::Named("T".into(), vec![])]);
    assert_eq!(p.enums[1].generics, ["T", "E"]);
    let returns: Vec<_> = p
        .functions
        .iter()
        .map(|f| {
            let StmtKind::Return(Some(e)) = &f.body[0].kind else {
                panic!()
            };
            e
        })
        .collect();
    assert!(
        matches!(&returns[0].kind,ExprKind::EnumVariant{name,type_args,variant} if name=="Option" && type_args==&[Type::I64] && variant=="None")
    );
    assert!(
        matches!(&returns[1].kind,ExprKind::EnumConstruct{name,type_args,variant,args} if name=="Option" && type_args==&[Type::I64] && variant=="Some" && matches!(&args[0].kind,ExprKind::GenericCall{name,..} if name=="identity"))
    );
    assert!(
        matches!(&returns[2].kind,ExprKind::EnumConstruct{name,type_args,variant,args} if name=="Result" && type_args==&[Type::I64,Type::Bool] && variant=="Err" && args[0].kind==ExprKind::Bool(false))
    );
    assert!(
        matches!(&returns[3].kind,ExprKind::EnumVariant{name,type_args,variant} if name=="State" && type_args.is_empty() && variant=="Ready")
    );
    assert!(matches!(&returns[4].kind,ExprKind::Call(name,_) if name=="Maybe::Some"));
    for (e, spelling) in returns.into_iter().zip([
        "Option::<i64>::None",
        "Option::<i64>::Some(identity::<i64>(1))",
        "Result::<i64,bool>::Err(false)",
        "State::Ready",
        "Maybe::Some(1)",
    ]) {
        assert_eq!(&source[e.span.start..e.span.end], spelling);
    }
}

#[test]
fn generic_enum_paths_in_match_and_contracts_share_type_arguments() {
    let source = r#"
fn unwrap<T>(x:Option<T>,default:T)->T
    ensures { !is_variant(x,Option::<T>::Some) || payload(x,Option::<T>::Some,0)==result }
{
    match x {
        Option::<T>::None => {return default;},
        Option::<T>::Some(value) => {return value;},
    }
}
"#;
    let f = parse(source).unwrap().functions.remove(0);
    let ExprKind::Binary(BinOp::Or, tag, eq) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Unary(_, test) = &tag.kind else {
        panic!()
    };
    let args = vec![Type::Named("T".into(), vec![])];
    assert!(
        matches!(&test.kind,ExprKind::IsVariant{enum_name,type_args,variant,..}
        if enum_name=="Option" && type_args==&args && variant=="Some")
    );
    let ExprKind::Binary(BinOp::Eq, left, _) = &eq.kind else {
        panic!()
    };
    assert!(
        matches!(&left.kind,ExprKind::Payload{enum_name,type_args,variant,index,..}
        if enum_name=="Option" && type_args==&args && variant=="Some" && *index==0)
    );
    assert_eq!(
        &source[test.span.start..test.span.end],
        "is_variant(x,Option::<T>::Some)"
    );
    assert_eq!(
        &source[left.span.start..left.span.end],
        "payload(x,Option::<T>::Some,0)"
    );
    let StmtKind::Match { arms, .. } = &f.body[0].kind else {
        panic!()
    };
    assert_eq!(arms[0].enum_name, "Option");
    assert_eq!(arms[0].type_args, args);
    assert_eq!(arms[0].variant, "None");
    assert!(arms[0].bindings.is_empty());
    assert_eq!(arms[1].type_args, args);
    assert_eq!(arms[1].bindings, ["value"]);
    assert_eq!(
        &source[arms[1].span.start..arms[1].span.end],
        "Option::<T>::Some(value) => {return value;}"
    );
}

#[test]
fn aliases_and_nested_type_arguments_parse_without_claiming_layout_admission() {
    let source = r#"
use crate::core_types::Result as Answer;
fn f()->Answer<Box<i64>,Option<bool>> {
    return Answer::<Box<i64>,Option<bool>>::Err(Option::<bool>::None);
}
"#;
    let file = parse_module(source).unwrap();
    assert_eq!(file.imports[0].alias.as_deref(), Some("Answer"));
    let StmtKind::Return(Some(e)) = &file.program.functions[0].body[0].kind else {
        panic!()
    };
    let ExprKind::EnumConstruct {
        name,
        type_args,
        variant,
        args,
    } = &e.kind
    else {
        panic!()
    };
    assert_eq!(name, "Answer");
    assert_eq!(variant, "Err");
    assert_eq!(
        type_args,
        &[
            Type::Named("Box".into(), vec![Type::I64]),
            Type::Named("Option".into(), vec![Type::Bool]),
        ]
    );
    assert!(
        matches!(&args[0].kind,ExprKind::EnumVariant{name,type_args,variant} if name=="Option" && type_args==&[Type::Bool] && variant=="None")
    );
}

#[test]
fn explicit_generic_paths_reject_malformed_arguments_and_patterns() {
    for (text, token) in [
        ("return Option::<>::None;", ">"),
        ("return Option::<i64>::;", ";"),
        ("return Option::<i64>::None();", ")"),
        ("return Option::<i64>::Some(,);", ","),
        ("return Option::<i64,bool,,>::Some(1);", ","),
        ("return Option::<i64>::Some::Extra(1);", "::"),
        ("return Option<i64>::Some(1);", "i64"),
        ("return pkg::Option::<i64>::Some(1);", "<"),
        ("return is_variant(x,Option::<i64>);", ")"),
        ("return is_variant(x,Option::<i64>::Some());", "("),
        ("return payload(x,Option::<i64>::Some,foo);", "foo"),
        ("match x {Option::<i64>::Some()=>{}}", ")"),
        ("match x {Option::<i64>::Some(_)=>{}}", "_"),
        ("match x {Option::<i64>::Some(1)=>{}}", "1"),
        ("match x {Option::<i64>::=>{}}", "=>"),
    ] {
        let source = format!("fn f() {{{text}}}");
        let d = parse(&source).unwrap_err().remove(0);
        assert_eq!(&source[d.span.start..d.span.end], token, "{source}: {d:?}");
    }
}

#[test]
fn generic_enum_names_and_type_arguments_cannot_use_generated_prefixes() {
    for name in ["__rable_mono_3_Box_i64", "__rable_module_1_a_1_f"] {
        for text in [
            format!("return {name}::<i64>::None;"),
            format!("return Option::<{name}>::None;"),
            format!("return Option::<i64>::{name};"),
            format!("return is_variant(x,Option::<{name}>::Some);"),
            format!("match x {{Option::<{name}>::None=>{{}}}}"),
        ] {
            let source = format!("fn f() {{{text}}}");
            let d = parse(&source).unwrap_err().remove(0);
            assert_eq!(&source[d.span.start..d.span.end], name);
            assert!(d.message.contains("reserved"));
        }
    }
}

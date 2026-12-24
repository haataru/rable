use rable_syntax::{ConstArgument, ExprKind, StmtKind, Type, parse};

#[test]
fn explicit_record_const_binders_and_argument_kinds() {
    let p=parse("const CAP:u64=4; struct Buffer<T,const N:u64>{data:[T;N],live:bool} fn f(a:Buffer<u16,const CAP>){let x=new Buffer<u16,const 4>{data:[1,2,3,4],live:true};}").unwrap();
    let d = &p.structs[0];
    assert_eq!(d.generics, ["T"]);
    assert_eq!(d.const_generics, ["N"]);
    assert_eq!(
        d.fields[0].ty,
        Type::ArrayConst(Box::new(Type::Named("T".into(), vec![])), "N".into())
    );
    assert_eq!(
        p.functions[0].params[0].ty,
        Type::Named(
            "Buffer".into(),
            vec![Type::U16, Type::ConstArg(ConstArgument::Name("CAP".into()))]
        )
    );
    let StmtKind::Let { value, .. } = &p.functions[0].body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&value.kind,ExprKind::Record{type_args,..} if type_args==&vec![Type::U16,Type::ConstArg(ConstArgument::Literal(4))])
    );
    let q = parse("struct C<const N:u64>{data:[u8;N]} fn f(a:C<const 18446744073709551615>){}")
        .unwrap();
    assert_eq!(q.structs[0].const_generics, ["N"]);
    assert_eq!(
        q.functions[0].params[0].ty,
        Type::Named(
            "C".into(),
            vec![Type::ConstArg(ConstArgument::Literal(u64::MAX))]
        )
    );
}

#[test]
fn explicit_const_grammar_does_not_guess_names_or_extend_other_binders() {
    for s in [
        "struct C<const N:i64>{data:[u8;N]}",
        "struct C<const N:u64,T>{data:[T;N]}",
        "struct C<const N>{data:[u8;N]}",
        "fn f<const N:u64>(){}",
        "enum E<const N:u64>{A}",
        "fn f(a:const 4){}",
        "fn f(a:C<const -1>){}",
        "fn f(a:C<const 18446744073709551616>){}",
        "fn f(a:C<const 1+1>){}",
        "fn f(a:C<4>){}",
    ] {
        assert!(parse(s).is_err(), "{s}");
    }
    let p = parse("fn f(x:C<CAP>){}").unwrap();
    assert_eq!(
        p.functions[0].params[0].ty,
        Type::Named("C".into(), vec![Type::Named("CAP".into(), vec![])])
    );
}

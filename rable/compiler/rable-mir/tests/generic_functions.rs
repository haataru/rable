use rable_mir::*;
use rable_syntax as ast;

fn parse(src: &str) -> ast::Program {
    ast::parse(src).expect("fixture parses")
}
fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&parse(src))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn direct_ast_specialization_is_concrete_and_deterministic() {
    let mut p = parse(
        "#[total] fn identity<T>(x:T)->T ensures {result==old(x)} {return x;} fn f(x:i16)->i16{return identity(x);}",
    );
    let inferred = lower(&p).unwrap();
    let ast::StmtKind::Return(Some(e)) = &mut p.functions[1].body[0].kind else {
        panic!()
    };
    let ast::ExprKind::Call(name, args) = &e.kind else {
        panic!()
    };
    e.kind = ast::ExprKind::GenericCall {
        name: name.clone(),
        type_args: vec![ast::Type::I16],
        args: args.clone(),
    };
    let lowered = lower(&p).unwrap();
    assert_eq!(inferred, lowered);
    assert_eq!(lowered.functions.len(), 2);
    let name = "__rable_mono_fn_8_identity_i16";
    assert!(
        lowered.functions[0].blocks[0]
            .statements
            .iter()
            .any(|s| matches!(s,Statement::Call{function,..} if function==name))
    );
    let instance = lowered.functions.iter().find(|f| f.name == name).unwrap();
    assert_eq!(instance.ret, Ty::I16);
    assert_eq!(instance.locals[instance.params[0]].ty, Ty::I16);
    assert_eq!(lowered, lower(&p).unwrap());
}

#[test]
fn unused_templates_are_structurally_validated_not_universally_typechecked() {
    let p = lower_src(
        "fn id<T>(x:T)->T{return x;} fn math<T>(x:T)->T{return x+1;} fn main()->i64{return 1;}",
    )
    .unwrap();
    assert_eq!(p.functions.len(), 1);
    fail(
        "fn f<T,T>(x:T)->T{return x;}",
        "duplicate generic parameter",
    );
    fail("fn f<A,B,C,D,E>(){}", "1..=4");
    fail("fn f<T>(x:T)->T{ return unknown; }", "unknown local");
    fail("fn f<T>(x:T)->U{ return x; }", "unknown nominal type");
    fail("fn f<T>(x:T,x:T)->T{ return x; }", "duplicate local");
    fail(
        "fn f<T>(x:T)->T{if true{let y=x;}return y;}",
        "unknown local",
    );
    fail("fn f<T>(x:T)->T{return missing(x);}", "unknown function");
    fail(
        "fn f<T>(x:T)->T{return f(x);}",
        "requires explicit type arguments",
    );
    fail("fn main<T>(){}", "generic main");
}

#[test]
fn parsed_specializations_reuse_identity_across_widths_and_bool() {
    let p=lower_src("#[total] fn identity<T>(x:T)->T ensures {result==old(x)} {return x;} fn f(x:i8)->i8{return identity::<i8>(x);} fn g(x:u8)->u8{return identity::<u8>(x);} fn h(x:bool)->bool{return identity::<bool>(x);} fn again(x:i8)->i8{return identity::<i8>(x);}").unwrap();
    assert_eq!(p.functions.len(), 7);
    for (tag, t) in [("i8", Ty::I8), ("u8", Ty::U8), ("bool", Ty::Bool)] {
        let f = p
            .functions
            .iter()
            .find(|f| f.name == format!("__rable_mono_fn_8_identity_{tag}"))
            .unwrap();
        assert_eq!(f.ret, t);
    }
}
#[test]
fn bound_args_substitute_in_records_casts_quantifiers_and_nested_calls() {
    let src = "struct Pair<A,B>{a:A,b:B} #[total] fn id<T>(x:T)->T ensures{result==old(x)}{return x;} #[total] fn swap<A,B>(p:Pair<A,B>)->Pair<B,A> ensures{result.a==old(p).b&&result.b==old(p).a}{let q:Pair<B,A> =new Pair<B,A>{a:id::<B>(p.b),b:id::<A>(p.a)};return q;} #[total] fn casted<T>(x:T)->i64 ensures{forall n:T in 0..x {cast::<i64>(n)>=0}}{let y:T=cast::<T>(x);return cast::<i64>(y);} fn main()->bool{let p=new Pair<i8,u8>{a:-7,b:9};return swap::<i8,u8>(p).a==9&&casted::<u8>(1)==1;}";
    let p = lower_src(src).unwrap();
    let swap = p
        .functions
        .iter()
        .find(|f| f.name == "__rable_mono_fn_4_swap_i8_u8")
        .unwrap();
    let Ty::Record { name, fields } = &swap.ret else {
        panic!()
    };
    assert_eq!(name, "__rable_mono_4_Pair_u8_i8");
    assert_eq!(
        fields.iter().map(|(_, ty)| ty.clone()).collect::<Vec<_>>(),
        [Ty::U8, Ty::I8]
    );
    assert!(
        p.functions
            .iter()
            .any(|f| f.name == "__rable_mono_fn_2_id_i8")
    );
    assert!(
        p.functions
            .iter()
            .any(|f| f.name == "__rable_mono_fn_2_id_u8")
    );
    let casted = p
        .functions
        .iter()
        .find(|f| f.name == "__rable_mono_fn_6_casted_u8")
        .unwrap();
    let ExprKind::Quantifier { local, lower, .. } = &casted.ensures[0].kind else {
        panic!()
    };
    assert_eq!(casted.locals[*local].ty, Ty::U8);
    assert_eq!(lower.ty, Ty::U8);
}
#[test]
fn invalid_specialization_and_structural_uses_fail_closed() {
    fail(
        "#[total] fn id<T>(x:T)->T{return x;} fn main()->i8{return id(1);}",
        "explicit type arguments",
    );
    fail(
        "#[total] fn id<T>(x:T)->T{return x;} fn main()->i8{return id::<i8,u8>(1);}",
        "requires 1 explicit",
    );
    fail(
        "#[total] fn id<T>(x:T)->T{return x;} fn main()->i8{return id::<&i8>(1);}",
        "concrete bounded owned type",
    );
    fail(
        "#[total] fn id<T>(x:T)->T{return x;} fn main()->i8{return id::<i8>(true);}",
        "expected I8",
    );
    fail(
        "#[total] fn a(x:i8)->i8{return x;} fn main()->i8{return a::<i8>(1);}",
        "non-generic function",
    );
    fail(
        "fn id<T>(x:T)->T{return x;} fn main()->i8{return id::<i8>(1);}",
        "explicitly #[total]",
    );
    fail(
        "#[total] fn a<T>(x:T)->T{return x+1;} fn main()->bool{let n=a::<i8>(1);return a::<bool>(true);}",
        "cannot compare or compute",
    );
    fail(
        "#[total] fn id<T>(x:T)->T{return x;} fn f<T>(x:T)->T ensures {result==id::<T>(x)}{return x;}",
        "pure specifications",
    );
    fail(
        "#[total] fn id<T>(x:T)->T{return x;} fn f<T>(x:T)->T{return id::<Unknown>(x);}",
        "unknown nominal type",
    );
    fail("fn f<T>(x:T)->T{return result;}", "postcondition");
    fail("fn f<T>(x:T)->T{return old(x);}", "postcondition");
    fail(
        "enum E{A,B} fn f<T>(x:T,s:E)->T{match s{E::A=>{return x;}}}",
        "nonexhaustive match",
    );
    fail(
        "struct B<T>{v:T} fn f<T>(x:T)->B<T>{return new B<T>{wrong:x};}",
        "unknown or duplicate initializer",
    );
}
#[test]
fn recursive_instances_are_bounded_and_rejected_by_call_graph() {
    fail(
        "#[total] fn rec<T>(x:T)->T{return rec::<T>(x);} fn main()->i8{return rec::<i8>(1);}",
        "recursive",
    );
    fail(
        "#[total] fn a<T>(x:T)->T{return b::<T>(x);} #[total] fn b<T>(x:T)->T{return a::<T>(x);} fn main()->i8{return a::<i8>(1);}",
        "recursive call cycle",
    );
    fail(
        "#[total] fn rec<T>()->u8{return rec::<u8>();} fn main()->u8{return rec::<i8>();}",
        "recursive",
    );
}
#[test]
fn function_instance_limit_and_generated_entry_boundary() {
    let names = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"];
    let mut source = String::from("#[total] fn g<A,B,C>()->i64{return 1;}");
    for i in 0..256 {
        let (a, b, c) = (names[i / 81], names[(i / 9) % 9], names[i % 9]);
        source.push_str(&format!("fn f{i}()->i64{{return g::<{a},{b},{c}>();}}"));
    }
    source.push_str("fn again()->i64{return g::<i8,i8,i8>();}");
    let p = lower_src(&source).unwrap();
    assert_eq!(p.functions.len(), 513);
    source.push_str("fn excess()->i64{return g::<i64,u8,u8>();}");
    fail(&source, "function monomorphization limit 256");
    let p=lower_src("#[verified] #[total] fn g<T>()->i64{return 1;} #[verified] #[total] fn entry()->i64{return g::<i8>();}").unwrap();
    assert!(freestanding_entry(&p, "entry").is_ok());
    assert!(freestanding_entry(&p, "g").is_err());
    assert!(freestanding_entry(&p, "__rable_mono_fn_1_g_i8").is_err());
}

#[test]
fn aggregate_instance_keys_are_nominal_ordered_and_deduplicated() {
    let source = "
        struct A{x:u8} struct B{x:u8} enum E{A,B}
        #[total] fn marker<X,Y>()->i64{return 0;}
        const CAP:u64=0;
        fn main()->i64{
            let a=marker::<A,B>(); let b=marker::<B,A>();
            let c=marker::<A,[B;CAP]>(); let d=marker::<A,[B;0]>();
            let e=marker::<A,[A;0]>(); let f=marker::<E,B>();
            return 0;
        }";
    let p = lower_src(source).unwrap();
    let main = &p.functions[0];
    let targets: Vec<_> = main
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Call { function, .. } = s {
                Some(function.as_str())
            } else {
                None
            }
        })
        .collect();
    assert_eq!(targets.len(), 6);
    assert_eq!(targets[2], targets[3]);
    assert_eq!(
        targets
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        5
    );
    assert_eq!(p.functions.len(), 6);
    let bytes = encode_program(&p).unwrap();
    assert_eq!(decode_program(&bytes).unwrap(), p);
    assert_eq!(bytes, encode_program(&lower_src(source).unwrap()).unwrap());
}

#[test]
fn function_arguments_obey_the_ordinary_owned_abi_even_when_phantom() {
    let marker = "struct R{n:i64} enum E{A,B} #[total] fn marker<T>()->u8{return 0;}";
    for arg in ["&i64", "&mut [i64;2]", "[i64]", "[[i64;1];1]"] {
        fail(
            &format!("{marker} fn main()->u8{{return marker::<{arg}>();}}"),
            "concrete bounded owned type",
        );
    }
    for arg in ["[u8;17]", "[R;33]", "[E;0]"] {
        fail(
            &format!("{marker} fn main()->u8{{return marker::<{arg}>();}}"),
            "unsupported owned ABI layout",
        );
    }
    lower_src(&format!(
        "{marker} fn main()->u8{{return marker::<[u8;16]>();}}"
    ))
    .unwrap();
    fail(
        "struct A{x:u8} struct B{x:u8} #[total] fn id<T>(v:T)->T{return v;}
          #[total] fn sample()->B{return id::<A>(new B{x:1});}",
        "expected",
    );
    // A nominal sum is not an owned record field (including via substitution).
    fail(
        "struct B<U>{x:U} enum A{Some(u8)} #[total] fn wrap<T>(v:T)->B<T>{return new B<T>{x:v};}
          fn main()->u8{let x=wrap::<A>(A::Some(1));return 0;}",
        "record field",
    );
    fail(
        "#[total] fn id<T>(v:T,other:T)->T{return v;}
          #[total] fn sample(x:[u8;16])->[u8;16]{return id::<[u8;16]>(x,x);}",
        "32 flattened ABI words",
    );
}

#[test]
fn aggregate_bound_can_be_forwarded_to_a_direct_nested_sum() {
    let wrap = "struct R{value:i64} enum Maybe<T>{None,Some(T)}
                #[total] fn wrap<T>(x:T)->Maybe<T>{return Maybe::<T>::Some(x);}";
    let p = lower_src(&format!(
        "{wrap} #[total] fn sample()->Maybe<R>{{return wrap::<R>(new R{{value:42}});}}"
    ))
    .unwrap();
    assert_eq!(p.functions[0].ret, p.functions[1].ret);
    let nested = lower_src(&format!(
        "{wrap} #[total] fn sample(v:Maybe<R>)->Maybe<Maybe<R>>{{return wrap::<Maybe<R>>(v);}}"
    ))
    .unwrap();
    let t = &nested.functions[0].ret;
    assert_eq!(t.sum_layout().unwrap().words, 3);
    assert!(
        matches!(t, Ty::Sum { variants, .. } if variants[1].1[0] == nested.functions[0].locals[0].ty)
    );
    assert_eq!(&nested.functions[1].ret, t);
    // Record specializations still cannot acquire the nested sum's layout.
    fail(
        &format!("{wrap} struct Holder<T>{{value:T}} fn f(x:Holder<Maybe<R>>){{}}"),
        "generic record arguments",
    );
}

#[test]
fn scalar_inference_respects_scope_and_exact_evidence() {
    let source = "
        const LIMIT:u32=17;
        #[total] fn same<T>(left:T,right:T)->T { return left; }
        #[total] fn choose<A,B>(a:A,b:B)->A { return a; }
        fn scalar(x:i16)->i16 {
            let outer = same(x,0);
            {
                let x:u8=42;
                let inner = same(x,42);
            }
            return choose(x,true);
        }
        fn known()->u32 { return same(LIMIT,cast::<u32>(1)); }";
    let p = lower_src(source).unwrap();
    for suffix in ["same_i16", "same_u8", "same_u32", "choose_i16_bool"] {
        assert!(
            p.functions.iter().any(|f| f.name.ends_with(suffix)),
            "{suffix}"
        );
    }
    for (body, needle) in [
        (
            "let x:u8=1; let y:i8=1; let a=same(x,y);",
            "conflicting type evidence",
        ),
        (
            "let x:u8=1; {let x=2; let a=same(x,1);}",
            "cannot infer type",
        ),
        (
            "let x:u8=1; {let x:bool=true; let a=same(x,1);}",
            "cannot be represented as Bool",
        ),
        ("let a=same(1,2);", "explicit type arguments"),
        (
            "let a=same(true,cast::<u8>(1));",
            "conflicting type evidence",
        ),
    ] {
        fail(
            &format!("#[total] fn same<T>(x:T,y:T)->T{{return x;}} fn f(){{{body}}}"),
            needle,
        );
    }
    fail(
        "#[total] fn phantom<T,E>(x:T)->T{return x;} fn f(x:u8)->u8{return phantom(x);}",
        "cannot infer type parameter 'E'",
    );
    fail(
        "#[total] fn f<T,const N:u64>(x:T)->T{return x;} fn g(x:u8)->u8{return f(x);}",
        "cannot infer const parameter",
    );
    fail(
        "#[total] fn same<T>(x:T,y:T)->T{return x;} fn g(x:u8)->u8{return same(x,256);}",
        "cannot be represented as U8",
    );
}

#[test]
fn aggregate_inference_reuses_exact_abi_instances() {
    let source = "
        struct Box<T>{value:T}
        const CAP:u64=2;
        #[total] fn identity<T>(x:T)->T{return x;}
        #[total] fn first<T>(x:T,y:T)->T{return x;}
        #[total] fn a(x:Box<u8>)->Box<u8>{return identity(x);}
        #[total] fn b(x:[u8;CAP],y:[u8;2])->[u8;2]{return first(x,y);}
        #[total] fn c(x:[Box<u8>;CAP],y:[Box<u8>;2])->[Box<u8>;2]{return first(x,y);}
        #[total] fn d(x:[u8;2])->[u8;2]{return identity(x);}
        #[total] fn e(x:Box<u8>)->Box<u8>{return identity::<Box<u8>>(x);}
    ";
    let p = lower_src(source).unwrap();
    // a and e share their identity; b/c differ despite the same word width.
    assert_eq!(p.functions.len(), 9);
    let mut ast = parse(source);
    // Compare using the exact same source spans and compiler state.
    for i in [2, 3, 4, 5] {
        let t = ast.functions[i].params[0].ty.clone();
        let ast::StmtKind::Return(Some(e)) = &mut ast.functions[i].body[0].kind else {
            panic!()
        };
        let ast::ExprKind::Call(name, args) = &e.kind else {
            panic!()
        };
        e.kind = ast::ExprKind::GenericCall {
            name: name.clone(),
            type_args: vec![t],
            args: args.clone(),
        };
    }
    assert_eq!(p, lower(&ast).unwrap());
}

#[test]
fn aggregate_inference_does_not_infer_nominals_by_layout_or_escape_bounds() {
    let prefix = "struct A{x:u8} struct B{x:u8} struct Box<T>{value:T}
        enum E{A,B}
        #[total] fn id<T>(v:T)->T{return v;}
        #[total] fn pair<T>(a:T,b:T)->T{return a;}";
    for (body, needle) in [
        (
            "fn g(a:A,b:B)->A{return pair(a,b);}",
            "conflicting type evidence",
        ),
        (
            "fn g(a:[u8;2],b:[u8;3])->[u8;2]{return pair(a,b);}",
            "conflicting type evidence",
        ),
        (
            "fn g(a:Box<u8>,b:Box<i8>)->Box<u8>{return pair(a,b);}",
            "conflicting type evidence",
        ),
        (
            "fn g(a:[u8;17])->[u8;17]{return id(a);}",
            "unsupported owned ABI layout",
        ),
        ("fn g(a:&u8){let v=id(a);}", "cannot infer type"),
        ("fn g(a:E)->E{return id(a);}", "cannot infer type"),
        ("fn g(){let n=id([1,2]);}", "cannot infer type"),
        ("fn g(){let n=id(new A{x:1});}", "cannot infer type"),
        (
            "fn g(a:[u8;16],b:[u8;16])->[u8;16]{return pair(a,b);}",
            "32 flattened ABI words",
        ),
        (
            "#[total] fn g(a:A)->A{{let a:u8=1;let x=id(a);}return id(a);}",
            "",
        ),
        ("fn g(a:A){ {let a=new B{x:1}; let v=id(a);} }", ""),
    ] {
        let src = format!("{prefix} {body}");
        if needle.is_empty() {
            lower_src(&src).unwrap();
        } else {
            fail(&src, needle);
        }
    }
}

#[test]
fn aggregate_inference_preserves_import_identity_and_constant_aliases() {
    let a = "pub struct Box<T>{value:T} pub const N:u64=2;";
    let b = "#[total] pub fn pick<T>(a:T,b:T)->T { return a; }";
    let main =
        "mod a; mod b; use crate::a::Box; use crate::a::Box as Alias; use crate::a::N as CAP;
        use crate::b::pick;
        #[total] fn test(x:[Box<u8>;CAP],y:[Alias<u8>;2])->[Box<u8>;2]{return pick(x,y);}";
    let units = [
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: ast::parse_module(main).unwrap(),
        },
        ModuleUnit {
            path: vec!["a".into()],
            offset: 1000,
            file: ast::parse_module(a).unwrap(),
        },
        ModuleUnit {
            path: vec!["b".into()],
            offset: 2000,
            file: ast::parse_module(b).unwrap(),
        },
    ];
    let p = lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_eq!(p.functions.len(), 2);
    assert_eq!(p.functions[0].ret, p.functions[1].ret);
}

#[test]
fn structural_inference_selects_same_specialization_as_explicit_call() {
    let source = "
        struct Box<T>{value:T}
        struct Pair<A,B>{a:A,b:B}
        const CAP:u64=2;
        #[total] fn unpack<T>(x:Box<T>)->T{return x.value;}
        #[total] fn first<T>(x:[T;2])->T{return x[0];}
        #[total] fn left<T>(x:Pair<T,u8>)->T{return x.a;}
        #[total] fn repeated<T>(x:Pair<T,T>,y:T)->T{return x.b;}
        #[total] fn a(x:Box<u16>)->u16{return unpack(x);}
        #[total] fn b(x:[u16;CAP])->u16{return first(x);}
        #[total] fn c(x:Pair<i8,u8>)->i8{return left(x);}
        #[total] fn d(x:Pair<u8,u8>,y:u8)->u8{return repeated(x,y);}
        #[total] fn e(x:[Box<u16>;2])->Box<u16>{return first(x);}
    ";
    let inferred = lower_src(source).unwrap();
    let mut ast = parse(source);
    let args = [
        ast::Type::U16,
        ast::Type::U16,
        ast::Type::I8,
        ast::Type::U8,
        ast::Type::Named("Box".into(), vec![ast::Type::U16]),
    ];
    for (i, t) in args.into_iter().enumerate() {
        let ast::StmtKind::Return(Some(e)) = &mut ast.functions[i + 4].body[0].kind else {
            panic!()
        };
        let ast::ExprKind::Call(name, args) = &e.kind else {
            panic!()
        };
        e.kind = ast::ExprKind::GenericCall {
            name: name.clone(),
            type_args: vec![t],
            args: args.clone(),
        };
    }
    assert_eq!(inferred, lower(&ast).unwrap());
}

#[test]
fn structural_inference_only_admits_exact_copy_shapes() {
    let prefix = "struct Box<T>{value:T} struct Other<T>{value:T}
        struct Pair<A,B>{a:A,b:B} struct Buf<T,const N:u64>{data:[T;N]}
        enum Maybe<T>{None,Some(T)}
        #[total] fn unpack<T>(x:Box<T>)->T{return x.value;}
        #[total] fn first<T>(x:[T;2])->T{return x[0];}
        #[total] fn same<T>(x:Pair<T,T>)->T{return x.a;}
        #[total] fn both<T>(x:Box<T>,y:T)->T{return y;}
        #[total] fn fixed<T>(x:Pair<T,u8>)->T{return x.a;}
        #[total] fn nested<T>(x:Box<Box<T>>)->T{return x.value.value;}
        #[total] fn const_record<T>(x:Buf<T,const 2>)->T{return x.data[0];}
        #[total] fn from_sum<T>(x:Maybe<T>)->bool{return is_variant(x,Maybe::<T>::Some);}";
    for (body, needle) in [
        (
            "fn f(x:Other<u8>)->u8{return unpack(x);}",
            "cannot infer type",
        ),
        ("fn f(x:[u8;3])->u8{return first(x);}", "cannot infer type"),
        (
            "fn f(x:Pair<u8,i8>)->u8{return same(x);}",
            "conflicting type evidence",
        ),
        (
            "fn f(x:Box<u8>,y:i8)->i8{return both(x,y);}",
            "conflicting type evidence",
        ),
        (
            "fn f(x:Pair<u8,i8>)->u8{return fixed(x);}",
            "cannot infer type",
        ),
        ("fn f(x:Box<Box<u8>>)->u8{return nested(x);}", ""),
        ("fn f(x:Buf<u8,const 2>)->u8{return const_record(x);}", ""),
        (
            "fn f(x:Buf<u8,const 3>)->u8{return const_record(x);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Maybe<u8>)->bool{return from_sum(x);}",
            "cannot infer type",
        ),
        (
            "fn f()->u8{return unpack(new Box<u8>{value:1});}",
            "cannot infer type",
        ),
        ("fn f()->u8{return first([1,2]);}", "cannot infer type"),
        (
            "fn f(x:Box<u8>)->i8{{let x:Box<i8>=new Box<i8>{value:-1}; return unpack(x);}}",
            "",
        ),
    ] {
        let src = format!("{prefix} {body}");
        if needle.is_empty() {
            lower_src(&src).unwrap();
        } else {
            fail(&src, needle);
        }
    }
}

#[test]
fn structural_inference_respects_resolved_nominal_module_identity() {
    let a = "pub struct Box<T>{value:T} #[total] pub fn unpack<T>(x:Box<T>)->T{return x.value;}";
    let b = "pub struct Box<T>{value:T}";
    for (import, ok) in [("crate::a::Box", true), ("crate::b::Box", false)] {
        let main = format!(
            "mod a; mod b; use {import} as Reading; use crate::a::unpack;
            #[total] fn sample(x:Reading<u16>)->u16{{return unpack(x);}}"
        );
        let units = [
            ModuleUnit {
                path: vec![],
                offset: 0,
                file: ast::parse_module(&main).unwrap(),
            },
            ModuleUnit {
                path: vec!["a".into()],
                offset: 1000,
                file: ast::parse_module(a).unwrap(),
            },
            ModuleUnit {
                path: vec!["b".into()],
                offset: 2000,
                file: ast::parse_module(b).unwrap(),
            },
        ];
        let result = lower(&resolve_modules(&units).unwrap());
        if ok {
            result.unwrap();
        } else {
            assert!(
                result
                    .unwrap_err()
                    .iter()
                    .any(|e| e.message.contains("cannot infer type"))
            );
        }
    }
}

#[test]
fn nested_record_and_array_patterns_reuse_explicit_specializations() {
    let source = "
        struct Box<T>{value:T}
        struct Pair<A,B>{a:A,b:B}
        struct Marker{flag:bool}
        const CAP:u64=2;
        #[total] fn unpack<T>(x:Box<Box<T>>)->T{return x.value.value;}
        #[total] fn first<T>(x:[Box<T>;2])->T{return x[0].value;}
        #[total] fn boxed_array<T>(x:Box<[T;2]>)->T{return x.value[0];}
        #[total] fn left<T>(x:Pair<Box<T>,Marker>)->T{return x.a.value;}
        #[total] fn a(x:Box<Box<u16>>)->u16{return unpack(x);}
        #[total] fn b(x:[Box<u16>;CAP])->u16{return first(x);}
        #[total] fn c(x:Box<[u16;CAP]>)->u16{return boxed_array(x);}
        #[total] fn d(x:Pair<Box<u16>,Marker>)->u16{return left(x);}
    ";
    let inferred = lower_src(source).unwrap();
    let mut ast = parse(source);
    for f in &mut ast.functions[4..] {
        let ast::StmtKind::Return(Some(e)) = &mut f.body[0].kind else {
            panic!()
        };
        let ast::ExprKind::Call(name, args) = &e.kind else {
            panic!()
        };
        e.kind = ast::ExprKind::GenericCall {
            name: name.clone(),
            type_args: vec![ast::Type::U16],
            args: args.clone(),
        };
    }
    assert_eq!(inferred, lower(&ast).unwrap());
}

#[test]
fn nested_evidence_is_atomic_and_respects_existing_shape_limits() {
    let prefix = "struct Box<T>{value:T} struct Other<T>{value:T}
        struct Pair<A,B>{a:A,b:B} struct Marker{flag:bool} struct OtherMarker{flag:bool}
        #[total] fn same<T>(x:Pair<Box<T>,Box<T>>)->T{return x.a.value;}
        #[total] fn fixed<T>(x:Pair<Box<T>,u8>)->T{return x.a.value;}
        #[total] fn marked<T>(x:Pair<Box<T>,Marker>)->T{return x.a.value;}
        #[total] fn both<T>(x:Box<Box<T>>,y:T)->T{return y;}
        #[total] fn first<T>(x:[Box<T>;2])->T{return x[0].value;}
        #[total] fn unpack<T>(x:Box<Box<T>>)->T{return x.value.value;}";
    for (body, needle) in [
        (
            "fn f(x:Pair<Box<u8>,Box<i8>>)->u8{return same(x);}",
            "conflicting type evidence",
        ),
        (
            "fn f(x:Box<Box<u8>>,y:i8)->i8{return both(x,y);}",
            "conflicting type evidence",
        ),
        (
            "fn f(x:Pair<Box<u8>,i8>)->u8{return fixed(x);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Pair<Box<u8>,OtherMarker>)->u8{return marked(x);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Box<Other<u8>>)->u8{return unpack(x);}",
            "cannot infer type",
        ),
        (
            "fn f(x:[Box<u8>;3])->u8{return first(x);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Box<Box<u8>>)->u8{{let x= new Box<Other<u8>>{value:new Other<u8>{value:1}};return unpack(x);}}",
            "cannot infer type",
        ),
    ] {
        fail(&format!("{prefix} {body}"), needle);
    }
    // Exercise the admitted record depth and its first excluded depth,
    // with an otherwise identical explicit specialization.
    let mut formal = String::from("T");
    let mut actual = String::from("u8");
    for depth in 1..=MAX_RECORD_DEPTH + 1 {
        formal = format!("Box<{formal}>");
        actual = format!("Box<{actual}>");
        let fields = ".value".repeat(depth);
        let source = format!(
            "struct Box<T>{{value:T}} #[total] fn unpack<T>(x:{formal})->T{{return x{fields};}}
             fn sample(x:{actual})->u8{{return unpack(x);}}"
        );
        let inferred = lower_src(&source);
        let explicit = lower_src(&source.replace("unpack(x)", "unpack::<u8>(x)"));
        if depth <= MAX_RECORD_DEPTH {
            // This routine has no arithmetic proof checks with different spans.
            assert_eq!(inferred.unwrap(), explicit.unwrap(), "depth {depth}");
        } else {
            assert!(inferred.is_err() && explicit.is_err(), "depth {depth}");
        }
    }
}

#[test]
fn nested_pattern_resolves_inner_nominal_module_identity() {
    let a = "pub struct Box<T>{value:T} pub struct Outer<T>{value:T}
        #[total] pub fn unpack<T>(x:Outer<Box<T>>)->T{return x.value.value;}";
    let b = "pub struct Box<T>{value:T}";
    for (import, ok) in [("crate::a::Box", true), ("crate::b::Box", false)] {
        let main = format!(
            "mod a; mod b; use {import} as Inner; use crate::a::Outer; use crate::a::unpack;
            #[total] fn sample(x:Outer<Inner<u16>>)->u16{{return unpack(x);}}"
        );
        let units = [
            ModuleUnit {
                path: vec![],
                offset: 0,
                file: ast::parse_module(&main).unwrap(),
            },
            ModuleUnit {
                path: vec!["a".into()],
                offset: 1000,
                file: ast::parse_module(a).unwrap(),
            },
            ModuleUnit {
                path: vec!["b".into()],
                offset: 2000,
                file: ast::parse_module(b).unwrap(),
            },
        ];
        let result = lower(&resolve_modules(&units).unwrap());
        if ok {
            result.unwrap();
        } else {
            assert!(
                result
                    .unwrap_err()
                    .iter()
                    .any(|e| e.message.contains("cannot infer type"))
            );
        }
    }
}

#[test]
fn initializer_evidence_preserves_existing_inferred_local_types() {
    let source = "
        struct Box<T>{value:T}
        const CAP:u64=2;
        const NUMBER:u16=17;
        #[total] fn id<T>(v:T)->T{return v;}
        #[total] fn unpack<T>(v:Box<T>)->T{return v.value;}
        #[total] fn capacity<T,const N:u64>(v:[T;N])->u64{return N;}
        fn a()->bool{let v=true;let w=v;return id(w);}
        fn b()->u16{let v=cast::<u16>(42);let w=v;return id(w);}
        fn c()->u16{let v=new Box<u16>{value:42};let copy=v;return unpack(copy);}
        fn d()->u64{let v:[u8;CAP]=[1,2];let a=v;let b=a;return capacity(b);}
        fn e()->u16{let v=NUMBER;let n=v;return id(n);}
    ";
    let inferred = lower_src(source).unwrap();
    let mut ast = parse(source);
    let args = [
        vec![ast::Type::Bool],
        vec![ast::Type::U16],
        vec![ast::Type::U16],
        vec![
            ast::Type::U8,
            ast::Type::ConstArg(ast::ConstArgument::Literal(2)),
        ],
        vec![ast::Type::U16],
    ];
    for (f, args) in ast.functions[3..].iter_mut().zip(args) {
        let ast::StmtKind::Return(Some(e)) = &mut f.body.last_mut().unwrap().kind else {
            panic!()
        };
        let ast::ExprKind::Call(name, value_args) = &e.kind else {
            panic!()
        };
        e.kind = ast::ExprKind::GenericCall {
            name: name.clone(),
            type_args: args,
            args: value_args.clone(),
        };
    }
    assert_eq!(inferred, lower(&ast).unwrap());
}

#[test]
fn initializer_evidence_does_not_speculate_or_capture_shadowed_type() {
    let prefix = "struct A{x:u8} struct B{x:u8} struct Box<T>{value:T}
        #[total] fn id<T>(x:T)->T{return x;}
        #[total] fn same<T>(x:T,y:T)->T{return x;}
        #[total] fn get<T>(x:Box<T>)->T{return x.value;}
        #[total] fn called()->u8{return 42;}";
    for (body, needle) in [
        ("fn f()->u8{let n=1;return id(n);}", "cannot infer type"),
        ("fn f()->u8{let n=called();return id(n);}", ""),
        (
            "fn f()->u8{let n=id::<u8>(42);return id(n);}",
            "cannot infer type",
        ),
        (
            "fn f()->u8{let b=new Box<u8>{value:42};let n=b.value;return id(n);}",
            "cannot infer type",
        ),
        (
            "fn f(){let a=[true,false];let z=id(a);}",
            "cannot infer type",
        ),
        (
            "fn f(){let a=cast::<u8>(1);let b=a+1;let z=id(b);}",
            "cannot infer type",
        ),
        (
            "fn f(a:A,b:B){let x=a;let y=b;let z=same(x,y);}",
            "conflicting type evidence",
        ),
        (
            "fn f(){let b=new Box<u8>{value:true};let v=get(b);}",
            "expected U8",
        ),
        (
            "#[total] fn f(x:A)->A{{let x=new B{x:1};return id(x);}}",
            "expected",
        ),
        (
            "fn f(x:u8)->u8{{let x=1;return id(x);}}",
            "cannot infer type",
        ),
        ("fn f(x:u8)->u8{{let x=x;return id(x);}}", ""),
        (
            "fn f(){let mut x=true;let v=id(x);x=false;let w=id(x);}",
            "",
        ),
        (
            "fn f(){let x=new Box<Box<u8>>{value:new Box<u8>{value:1}};let z=id(x);}",
            "",
        ),
        ("fn f(x:u8)->u8{{let x=cast::<u8>(1);return id(x);}}", ""),
    ] {
        let src = format!("{prefix} {body}");
        if needle.is_empty() {
            lower_src(&src).unwrap();
        } else {
            fail(&src, needle);
        }
    }
}

#[test]
fn record_and_call_initializers_use_canonical_defining_module() {
    let a = "pub struct Box<T>{value:T} #[total] pub fn make()->Box<u16>{return new Box<u16>{value:42};} #[total] pub fn get<T>(x:Box<T>)->T{return x.value;}";
    let b = "pub struct Box<T>{value:T} #[total] pub fn make()->Box<u16>{return new Box<u16>{value:42};}";
    for (module, ok) in [("a", true), ("b", false)] {
        for (export, initializer) in [
            ("Box", "new Imported<u16>{value:42}"),
            ("make", "Imported()"),
        ] {
            let main = format!(
                "mod a; mod b; use crate::{module}::{export} as Imported; use crate::a::get;
            fn sample()->u16{{let item={initializer};let copy=item;return get(copy);}}"
            );
            let units = [
                ModuleUnit {
                    path: vec![],
                    offset: 0,
                    file: ast::parse_module(&main).unwrap(),
                },
                ModuleUnit {
                    path: vec!["a".into()],
                    offset: 1000,
                    file: ast::parse_module(a).unwrap(),
                },
                ModuleUnit {
                    path: vec!["b".into()],
                    offset: 2000,
                    file: ast::parse_module(b).unwrap(),
                },
            ];
            let result = lower(&resolve_modules(&units).unwrap());
            if ok {
                result.unwrap();
            } else {
                assert!(
                    result
                        .unwrap_err()
                        .iter()
                        .any(|e| e.message.contains("cannot infer type"))
                );
            }
        }
    }
}

#[test]
fn monomorphic_call_initializers_preserve_closed_result_identity() {
    // Declarations may follow the caller. The producer's result, not the
    // consumer's expected return type, supplies the witness.
    let src = "
        struct Packet<T>{value:T}
        const CAP:u64=2;
        #[total] fn unpack<T>(p:Packet<T>)->T{return p.value;}
        #[total] fn capacity<T,const N:u64>(p:[T;N])->u64{return N;}
        fn a()->i16{let p=read_packet();return unpack(p);}
        fn b()->u64{let p=read_samples();return capacity(p);}
        #[total] fn read_packet()->Packet<i16>{return new Packet<i16>{value:-42};}
        #[total] fn read_samples()->[u8;CAP]{return [12,30];}
    ";
    let inferred = lower_src(src).unwrap();
    let mut ast = parse(src);
    let args = [
        vec![ast::Type::I16],
        vec![
            ast::Type::U8,
            ast::Type::ConstArg(ast::ConstArgument::Literal(2)),
        ],
    ];
    for (f, args) in ast.functions[2..4].iter_mut().zip(args) {
        let ast::StmtKind::Return(Some(e)) = &mut f.body.last_mut().unwrap().kind else {
            panic!()
        };
        let ast::ExprKind::Call(name, xs) = &e.kind else {
            panic!()
        };
        e.kind = ast::ExprKind::GenericCall {
            name: name.clone(),
            type_args: args,
            args: xs.clone(),
        };
    }
    assert_eq!(inferred, lower(&ast).unwrap());
}

#[test]
fn call_result_inference_still_checks_the_producer_and_nominal_type() {
    let common = "
        struct Packet<T>{value:T} struct Other<T>{value:T}
        #[total] fn unpack<T>(p:Packet<T>)->T{return p.value;}
        #[total] fn same<T>(x:T)->T{return x;}
        #[total] fn fetch(x:i16)->Packet<i16>{return new Packet<i16>{value:x};}
        #[total] fn other()->Other<i16>{return new Other<i16>{value:42};}
    ";
    for (body, needle) in [
        (
            "fn f()->i16{let p=other();return unpack(p);}",
            "cannot infer type",
        ),
        (
            "fn f()->i16{let p=fetch(true);return unpack(p);}",
            "expected I16",
        ),
        (
            "fn f()->i16{let p=fetch(42);{let p=1;return same(p);}}",
            "cannot infer type",
        ),
        (
            "fn f()->i16{let p=fetch(42);let v=unpack(p);return same(v);}",
            "cannot infer type",
        ),
    ] {
        fail(&format!("{common} {body}"), needle);
    }
}

#[test]
fn declared_copy_record_fields_select_exact_explicit_specializations() {
    let source = r#"
        const WIDTH:u64=6;
        struct TokenSpan{bytes:[u8;WIDTH],start:u64}
        struct Packed{span:TokenSpan}
        struct Bank<const N:u64>{used:u8}
        struct BankState{bank:Bank<const 2>}
        struct Scalar{code:u16}
        #[total] fn count<T,const N:u64>(x:[T;N])->u64{return N;}
        #[total] fn bank_count<const N:u64>(x:Bank<const N>)->u64{return N;}
        #[total] fn id<T>(x:T)->T{return x;}
        #[total] fn make()->TokenSpan{return new TokenSpan{bytes:[1,2,3,4,5,6],start:0};}
        fn a(x:TokenSpan)->u64{return count(x.bytes);}
        fn b(x:Packed)->u64{let a=x.span.bytes;let b=a;return count(b);}
        fn c()->u64{let x=make();return count(x.bytes);}
        fn d(x:BankState)->u64{return bank_count(x.bank);}
        fn e(x:Scalar)->u16{return id(x.code);}
    "#;
    let explicit = source
        .replace("count(x.bytes)", "count::<u8,const WIDTH>(x.bytes)")
        .replace("count(b)", "count::<u8,const 6>(b)")
        .replace("bank_count(x.bank)", "bank_count::<const 2>(x.bank)")
        .replace("id(x.code)", "id::<u16>(x.code)");
    let inferred = lower_src(source).unwrap();
    assert_eq!(inferred, lower_src(&explicit).unwrap());
    assert_eq!(inferred.functions.len(), 9);
}

#[test]
fn field_evidence_does_not_infer_from_untyped_or_unsupported_paths() {
    fail(
        "enum Choice{Yes,No} struct Wrapped{choice:Choice} #[total] fn id<T>(x:T)->T{return x;} fn f(x:Wrapped)->Choice{return id(x.choice);}",
        "cannot infer type",
    );
    let prefix = r#"
        struct A{value:u8}
        struct B{value:u8}
        struct Line{bytes:[u8;6],item:A}
        struct Other{bytes:[u8;5],item:B}
        struct Box<T>{value:T}
        #[total] fn id<T>(x:T)->T{return x;}
        #[total] fn same<T>(x:T,y:T)->T{return x;}
        #[total] fn count<T,const N:u64>(x:[T;N])->u64{return N;}
        #[total] fn both<T,const N:u64>(a:[T;N],b:[T;N])->u64{return N;}
        #[total] fn make()->Line{return new Line{bytes:[1,2,3,4,5,6],item:new A{value:1}};}
    "#;
    for (body, needle) in [
        (
            "fn f(a:Line,b:Other)->u64{return both(a.bytes,b.bytes);}",
            "conflicting capacity evidence",
        ),
        (
            "fn f(a:Line,b:Other)->A{return same(a.item,b.item);}",
            "conflicting type evidence",
        ),
        (
            "fn f()->u64{return count(make().bytes);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Line)->u64{return count(x.missing);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Box<u8>)->u8{return id(x.value);}",
            "cannot infer type",
        ),
        (
            "fn f()->u8{return id(make().bytes[0]);}",
            "cannot infer type",
        ),
        (
            "fn f(x:Line)->u64{{let x=1;return count(x.bytes);}}",
            "cannot infer type",
        ),
        ("fn f(x:Line)->u64{{let x=x;return count(x.bytes);}}", ""),
        (
            "fn f(x:&Line)->u64{return count(x.bytes);}",
            "cannot infer type",
        ),
        (
            "fn f()->u64{let x=new Line{bytes:[true,true,true,true,true,true],item:new A{value:1}};return count(x.bytes);}",
            "expected U8",
        ),
    ] {
        let source = format!("{prefix} {body}");
        if needle.is_empty() {
            lower_src(&source).unwrap();
        } else {
            fail(&source, needle);
        }
    }
}

#[test]
fn field_evidence_preserves_defining_module_capacity_and_nominal_identity() {
    let child = "const CAP:u64=2; pub struct Tag{v:u8} pub struct Packet{item:Tag,bytes:[u8;CAP]}";
    let project = |main: &str| {
        let units = [
            ModuleUnit {
                path: vec![],
                offset: 0,
                file: ast::parse_module(main).unwrap(),
            },
            ModuleUnit {
                path: vec!["a".into()],
                offset: 1000,
                file: ast::parse_module(child).unwrap(),
            },
            ModuleUnit {
                path: vec!["b".into()],
                offset: 2000,
                file: ast::parse_module(child).unwrap(),
            },
        ];
        lower(&resolve_modules(&units).unwrap())
    };
    let main = "mod a; mod b; use crate::a::Packet as A; use crate::b::Packet as B;
        const CAP:u64=3;
        #[total] fn count<T,const N:u64>(x:[T;N])->u64{return N;}
        #[total] fn same<T>(x:T,y:T)->T{return x;}
        fn f(x:A)->u64{return count(x.bytes);}";
    assert_eq!(
        project(main).unwrap(),
        project(&main.replace("count(x.bytes)", "count::<u8,const 2>(x.bytes)")).unwrap()
    );
    assert!(
        project(&format!(
            "{main} fn g(a:A,b:B){{let z=same(a.item,b.item);}}"
        ))
        .unwrap_err()
        .iter()
        .any(|e| e.message.contains("conflicting type evidence"))
    );
}

fn without_check_source_positions(mut program: Program) -> Program {
    // Explicit type arguments move source coordinates, not check identities,
    // predicates, CFG or typed operations. Compare the latter in full.
    for f in &mut program.functions {
        for b in &mut f.blocks {
            for s in &mut b.statements {
                if let Statement::Check { span, .. } = s {
                    span.start = 0;
                    span.end = 0;
                }
            }
        }
    }
    program
}

#[test]
fn known_copy_array_elements_select_exact_explicit_specializations() {
    let source = r#"
        const CAP:u64=3;
        struct Box<T>{value:T}
        struct Batch{readings:[i16;CAP]}
        #[total] fn id<T>(x:T)->T{return x;}
        #[total] fn unpack<T>(x:Box<T>)->T{return x.value;}
        fn a(x:[u16;2],i:u64)->u16{return id(x[i]);}
        fn b(x:Batch,i:i64)->i16{let value=x.readings[i];return id(value);}
        fn c(x:[Box<u8>;CAP],i:u64)->u8{return unpack(x[i]);}
    "#;
    let explicit = source
        .replace("id(x[i])", "id::<u16>(x[i])")
        .replace("id(value)", "id::<i16>(value)")
        .replace("unpack(x[i])", "unpack::<u8>(x[i])");
    assert_eq!(
        without_check_source_positions(lower_src(source).unwrap()),
        without_check_source_positions(lower_src(&explicit).unwrap())
    );
}

#[test]
fn array_element_evidence_retains_canonical_nominal_identity() {
    let module = "pub struct Tag{v:u8}";
    let project = |main: &str| {
        let units = [
            ModuleUnit {
                path: vec![],
                offset: 0,
                file: ast::parse_module(main).unwrap(),
            },
            ModuleUnit {
                path: vec!["a".into()],
                offset: 1000,
                file: ast::parse_module(module).unwrap(),
            },
            ModuleUnit {
                path: vec!["b".into()],
                offset: 2000,
                file: ast::parse_module(module).unwrap(),
            },
        ];
        lower(&resolve_modules(&units).unwrap())
    };
    let main = "mod a; mod b; use crate::a::Tag as A; use crate::b::Tag as B;
        #[total] fn id<T>(x:T)->T{return x;}
        #[total] fn same<T>(x:T,y:T)->T{return x;}
        #[total] fn f(x:[A;2],y:[B;2],i:u64)->A{let b=id(y[i]);return id(x[i]);}";
    assert_eq!(
        without_check_source_positions(project(main).unwrap()),
        without_check_source_positions(
            project(
                &main
                    .replace("id(y[i])", "id::<B>(y[i])")
                    .replace("id(x[i])", "id::<A>(x[i])")
            )
            .unwrap()
        )
    );
    assert!(
        project(&format!(
            "{main} fn g(x:[A;2],y:[B;2]){{let v=same(x[0],y[0]);}}"
        ))
        .unwrap_err()
        .iter()
        .any(|e| e.message.contains("conflicting type evidence"))
    );
}

#[test]
fn array_element_evidence_never_guesses_or_changes_index_types() {
    let prefix = "#[total] fn id<T>(x:T)->T{return x;}
        #[total] fn same<T>(x:T,y:T)->T{return x;}
        #[total] fn array()->[u8;2]{return [1,2];}";
    for (body, needle) in [
        ("fn f()->u8{return id([1,2][0]);}", "cannot infer type"),
        ("fn f()->u8{return id(array()[0]);}", "cannot infer type"),
        (
            "fn f(x:[u8;2])->u8{{let x=[1,2];return id(x[0]);}}",
            "cannot infer type",
        ),
        ("fn f(x:&[u8;2])->u8{return id(x[0]);}", "cannot infer type"),
        (
            "fn f(x:[u8;2],y:[u16;2])->u8{return same(x[0],y[0]);}",
            "conflicting type evidence",
        ),
        (
            "fn f(x:[u8;2])->u8{return id(x[true]);}",
            "array index must be i64 or u64",
        ),
    ] {
        fail(&format!("{prefix} {body}"), needle);
    }
}

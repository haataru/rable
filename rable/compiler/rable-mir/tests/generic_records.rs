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
fn explicit_instantiation_in_signatures_constructors_fields_and_contracts() {
    let src = "struct Box<T>{value:T} #[total] fn copy(x:Box<i16>)->Box<i16> ensures {result.value==old(x).value}{return x;} fn main()->bool{let y:Box<i16>=new Box<i16>{value:-42};return copy(y).value==-42;}";
    // The grammar separates '>' from '=' with whitespace.
    let src = src.replace(">=", "> =");
    let p = lower_src(&src).unwrap();
    let f = &p.functions[0];
    let t = Ty::Record {
        name: "__rable_mono_3_Box_i16".into(),
        fields: vec![("value".into(), Ty::I16)],
    };
    assert_eq!(f.locals[0].ty, t);
    assert_eq!(f.ret, t);
    let ExprKind::Binary(BinOp::Eq, left, right) = &f.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Field(base, 0) = &left.kind else {
        panic!()
    };
    assert_eq!(base.ty, t);
    assert_eq!(base.kind, ExprKind::Result);
    let ExprKind::Field(base, 0) = &right.kind else {
        panic!()
    };
    assert_eq!(base.ty, t);
    assert_eq!(base.kind, ExprKind::Old(0));
    assert_eq!(p, lower_src(&src).unwrap(), "deterministic specialization");
}
#[test]
fn nominal_identity_distinguishes_template_args_order_and_name() {
    let p=lower_src("struct Pair<A,B>{a:A,b:B} struct Twin<A,B>{a:A,b:B} fn f(a:Pair<u8,i8>,b:Pair<i8,u8>,c:Twin<u8,i8>,d:Pair<u8,i8>){}").unwrap();
    let locals = &p.functions[0].locals;
    let names = locals
        .iter()
        .map(|l| {
            if let Ty::Record { name, .. } = &l.ty {
                name.as_str()
            } else {
                panic!()
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "__rable_mono_4_Pair_u8_i8",
            "__rable_mono_4_Pair_i8_u8",
            "__rable_mono_4_Twin_u8_i8",
            "__rable_mono_4_Pair_u8_i8"
        ]
    );
    assert_eq!(locals[0].ty, locals[3].ty);
    assert_ne!(locals[0].ty, locals[1].ty);
    assert_ne!(locals[0].ty, locals[2].ty);
    fail(
        "struct Box<T>{value:T} fn f(x:Box<i8>){let mut a:Box<u8> =new Box<u8>{value:0};a=x;}",
        "expected Record",
    );
    fail(
        "struct Box<T>{value:T} fn f(){let x:Box<i8> =new Box<u8>{value:0};}",
        "expected Record",
    );
    fail(
        "struct Box<T>{v:bool} fn f(x:Box<i8>,y:Box<u8>){let mut a=x;a=y;}",
        "expected Record",
    );
}
#[test]
fn validates_unused_templates_and_namespaces() {
    // An unused valid template produces no executable type or function.
    let p = lower_src("struct Box<T>{value:T,id:u16} fn main()->i64{return 1;}").unwrap();
    assert_eq!(p.functions.len(), 1);
    assert!(p.functions[0].locals.is_empty());
    fail("struct B<T,T>{value:T}", "duplicate generic parameter");
    fail("struct B<A,B,C,D,E>{value:A}", "1..=4");
    fail("struct B<T>{value:U}", "exact bound type parameter");
    fail("struct B<T>{value:[T;2]}", "generic record field");
    fail("struct B<T>{value:&T}", "generic record field");
    fail("struct B<T>{value:B<T>}", "generic record field");
    fail("struct B<T>{value:T,value:i64}", "duplicate record field");
    fail("struct B<T>{}", "1..=16");
    fail(
        "struct B<T>{value:T} struct B{x:i64}",
        "conflicting record name",
    );
    fail("struct B<T>{value:T} enum B{A}", "conflicting enum name");
    fail("struct B<T>{value:T} fn B(){}", "conflicting record name");
    fail("fn f<T>(x:Unknown){}", "unknown nominal type");
    fail("enum E<T>{A([T;2])}", "generic enum payload");
}
#[test]
fn explicit_owned_argument_arity_and_dead_syntax_validation() {
    fail(
        "struct B<T>{v:T} fn f(x:B){}",
        "requires 1 explicit owned type arguments",
    );
    fail(
        "struct B<T>{v:T} fn f(){let x=new B{v:0};}",
        "requires 1 explicit owned type arguments",
    );
    fail("struct B<T>{v:T} fn f(x:B<i8,u8>){}", "requires 1 explicit");
    fail(
        "struct P{v:i64} fn f(x:P<i8>){}",
        "non-generic nominal type",
    );
    fail(
        "struct P{v:i64} fn f(){let x=new P<i8>{v:0};}",
        "non-generic nominal type",
    );
    fail(
        "struct B<T>{v:T} fn f(x:B<()>){}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} fn f(x:B<[[i8;1];1]>){}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} fn f(x:B<B<&i8>>){}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} enum E{A} fn f(x:B<E>){}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} fn f(){if false{let x=new B<()>{v:0};}}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} fn f()->bool ensures {true||new B<()>{v:0}.v==0}{return true;}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} fn f(){return;let x=new B<()>{v:0};}",
        "generic record arguments",
    );
    fail(
        "struct B<T>{v:T} fn f(x:i8)->i8{return cast::<B<i8>>(x).v;}",
        "cast target",
    );
}
#[test]
fn direct_ast_reserves_internal_prefix_in_every_identifier_path() {
    let prefix = "__rable_mono_3_Box_i8".to_owned();
    let base = parse("struct Box<T>{v:T} fn f(x:Box<i8>)->i8{return x.v;}");
    let reject = |p: ast::Program| {
        let e = lower(&p).unwrap_err();
        assert!(
            e.iter()
                .any(|d| d.message.contains("reserved compiler prefix")),
            "{e:?}"
        );
    };
    let mut p = base.clone();
    p.functions[0].name = prefix.clone();
    reject(p);
    let mut p = base.clone();
    p.structs[0].name = prefix.clone();
    reject(p);
    let mut p = base.clone();
    p.structs[0].fields[0].name = prefix.clone();
    reject(p);
    let mut p = base.clone();
    p.structs[0].generics[0] = prefix.clone();
    reject(p);
    let mut p = base.clone();
    p.functions[0].params[0].name = prefix.clone();
    reject(p);
    let mut p = base.clone();
    p.functions[0].params[0].ty = ast::Type::Named(prefix.clone(), vec![]);
    reject(p);
    let mut p = base.clone();
    p.functions[0].requires.push(ast::Expr {
        kind: ast::ExprKind::Call(format!("External::{prefix}"), vec![]),
        span: Span::default(),
    });
    reject(p);
    let mut p = base;
    p.functions[0].body.insert(
        0,
        ast::Stmt {
            kind: ast::StmtKind::Let {
                name: prefix,
                ty: None,
                mutable: false,
                value: ast::Expr {
                    kind: ast::ExprKind::Int(0),
                    span: Span::default(),
                },
            },
            span: Span::default(),
        },
    );
    reject(p);
}
#[test]
fn bounded_distinct_instances_and_reuse() {
    let names = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"];
    let mut source = String::from("struct G<A,B,C>{a:A,b:B,c:C}");
    for i in 0..256 {
        let (a, b, c) = (names[i / 81], names[(i / 9) % 9], names[i % 9]);
        source.push_str(&format!("fn f{i}(x:G<{a},{b},{c}>){{}}"));
    }
    source.push_str("fn again(x:G<i8,i8,i8>){}");
    let p = lower_src(&source).unwrap();
    assert_eq!(p.functions.len(), 257);
    source.push_str("fn excess(x:G<i64,u8,u8>){}");
    fail(&source, "monomorphization limit 256");
}

#[test]
fn aggregate_argument_names_and_layouts_are_closed_even_when_phantom() {
    let source = "struct A{x:u8} struct B{x:u8} struct G<T>{n:bool} const CAP:u64=0;
        fn f(a:G<[A;CAP]>,b:G<[A;0]>,c:G<[B;0]>,d:G<G<A>>,e:G<G<B>>){}";
    let p = lower_src(source).unwrap();
    let f = &p.functions[0];
    let types = f
        .params
        .iter()
        .map(|id| &f.locals[*id].ty)
        .collect::<Vec<_>>();
    assert_eq!(types[0], types[1]);
    assert_ne!(types[0], types[2]);
    assert_ne!(types[3], types[4]);
    assert_eq!(p, decode_program(&encode_program(&p).unwrap()).unwrap());
    assert_eq!(p, lower_src(source).unwrap());
    fail(
        "struct A{x:u8} struct B{x:u8} struct G<T>{n:bool}
          fn f(a:G<A>,b:G<B>){let mut c=a;c=b;}",
        "expected Record",
    );
    fail(
        "struct R{x:u8,y:u8} struct G<T>{n:bool} fn f(a:G<[R;32]>){}",
        "invalid bounded owned layout",
    );
    fail(
        "struct G<T>{n:bool} fn f(a:G<[u8;33]>){}",
        "length exceeds 32",
    );
    fail(
        "struct G<T>{value:T} enum E{A} fn f(a:G<E>){}",
        "generic record arguments",
    );
    fail(
        "struct G<T>{n:bool} struct R{p:R} fn f(a:G<R>){}",
        "recursive",
    );
}
#[test]
fn aggregate_field_shape_depth_and_width_limits_still_apply() {
    let base = "struct Box<T>{value:T} struct With<T>{values:T,extra:u8}";
    fail(&format!("{base} fn f(x:With<[u8;32]>){{}}"), "32");
    let mut name = "u8".to_owned();
    for _ in 0..8 {
        name = format!("Box<{name}>");
    }
    lower_src(&format!("{base} fn f(a:{name}){{}}")).unwrap();
    fail(&format!("{base} fn f(a:Box<{name}>){{}}"), "depth");
    fail(
        "struct R<T,const N:u64>{arr:[T;N]} fn f(a:R<[u8;1],const 1>){}",
        "record field",
    );
    // Preserve declaration-owned type identity when a same-spelled generic
    // argument occurs in the caller's lexical binding environment.
    let p = lower_src(
        "struct Leaf{x:u8} struct Box<T>{v:T}
        struct Buffer<T,const N:u64>{meta:Box<T>, data:[T;N]}
        #[total] fn consume<Leaf>(x:Leaf)->Buffer<Leaf,const 1>{
            return new Buffer<Leaf,const 1>{meta:new Box<Leaf>{v:x}, data:[x]};}
        #[total] fn f(x:Leaf)->Buffer<Leaf,const 1>{return consume::<Leaf>(x);}",
    )
    .unwrap();
    assert_eq!(p.functions[0].ret, p.functions[1].ret);
}

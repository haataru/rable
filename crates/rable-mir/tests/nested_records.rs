use rable_mir::*;

fn rec(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn leaf(name: &str, n: usize) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: (0..n).map(|i| (format!("x{i}"), Ty::U8)).collect(),
    }
}
fn lower_src(s: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(s).expect("fixture parses"))
}
fn fail(s: &str, needle: &str) {
    let errors = lower_src(s).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?} in {s}"
    );
}

#[test]
fn shared_layout_is_recursive_checked_and_exact_in_word_units() {
    let pair = rec("Pair", vec![("x", Ty::I8), ("y", Ty::Bool)]);
    let outer = rec(
        "Outer",
        vec![
            ("left", pair.clone()),
            ("flag", Ty::U64),
            ("right", pair.clone()),
        ],
    );
    assert_eq!(
        pair.record_layout().unwrap(),
        RecordLayout {
            words: 2,
            depth: 1,
            fields: vec![
                RecordFieldLayout {
                    offset: 0,
                    words: 1
                },
                RecordFieldLayout {
                    offset: 1,
                    words: 1
                }
            ]
        }
    );
    assert_eq!(
        outer.record_layout().unwrap(),
        RecordLayout {
            words: 5,
            depth: 2,
            fields: vec![
                RecordFieldLayout {
                    offset: 0,
                    words: 2
                },
                RecordFieldLayout {
                    offset: 2,
                    words: 1
                },
                RecordFieldLayout {
                    offset: 3,
                    words: 2
                }
            ]
        }
    );
    let max = leaf("Half", 16);
    assert_eq!(
        rec("Full", vec![("a", max.clone()), ("b", max.clone())])
            .record_layout()
            .unwrap()
            .words,
        MAX_RECORD_WORDS
    );
    assert!(
        rec("Over", vec![("a", max.clone()), ("b", max), ("c", Ty::U8)])
            .record_layout()
            .is_none()
    );
    let mut t = leaf("Leaf", 1);
    for i in 1..MAX_RECORD_DEPTH {
        t = rec(&format!("Depth{i}"), vec![("child", t)]);
    }
    assert_eq!(t.record_layout().unwrap().depth, MAX_RECORD_DEPTH);
    assert!(
        rec("OverDepth", vec![("child", t)])
            .record_layout()
            .is_none()
    );
}
#[test]
fn malformed_direct_nominal_trees_fail_closed() {
    let a = rec("A", vec![("x", Ty::I8)]);
    let b = rec("A", vec![("x", Ty::U8)]);
    for t in [
        Ty::I64,
        rec("Empty", vec![]),
        leaf("TooMany", 17),
        rec("Dup", vec![("x", Ty::I8), ("x", Ty::U8)]),
        rec("A", vec![("child", a.clone())]),
        rec("Mismatch", vec![("left", a), ("right", b)]),
        rec("Bad-Name", vec![("x", Ty::I8)]),
        rec("BadField", vec![("bad-field", Ty::I8)]),
        rec("Unit", vec![("x", Ty::Unit)]),
        rec(
            "ArrayField",
            vec![("x", Ty::Array(Box::new(Ty::Array(Box::new(Ty::I8), 1)), 1))],
        ),
        rec(
            "RefField",
            vec![(
                "x",
                Ty::Ref {
                    mutable: false,
                    inner: Box::new(Ty::I8),
                },
            )],
        ),
        rec("SliceField", vec![("x", Ty::Slice(Box::new(Ty::I8)))]),
        rec(
            "EnumField",
            vec![(
                "x",
                Ty::Enum {
                    name: "E".into(),
                    variants: vec!["A".into()],
                },
            )],
        ),
        rec(
            "SumField",
            vec![(
                "x",
                Ty::Sum {
                    name: "S".into(),
                    variants: vec![("A".into(), vec![Ty::I8])],
                },
            )],
        ),
    ] {
        assert!(t.record_layout().is_none(), "{t:?}");
    }
}
#[test]
fn source_declaration_dag_forward_references_and_nested_generic_child() {
    let p=lower_src("struct Outer{head:Pair,tail:Box<u8>} struct Box<T>{value:T} struct Pair{x:i64,y:bool} #[total] fn make(x:i64)->Outer ensures{result.head.x==old(x)&&result.tail.value==7}{return new Outer{tail:new Box<u8>{value:7},head:new Pair{x:x,y:true}};} fn main()->i64{return make(42).head.x;}").unwrap();
    let outer = &p.functions[0].ret;
    let layout = outer.record_layout().unwrap();
    assert_eq!((layout.words, layout.depth), (3, 2));
    assert_eq!(
        layout.fields[1],
        RecordFieldLayout {
            offset: 2,
            words: 1
        }
    );
    let Ty::Record { fields, .. } = outer else {
        panic!()
    };
    assert!(
        matches!(&fields[1].1,Ty::Record{name,..} if name.starts_with("__rable_mono_3_Box_u8"))
    );
    let root = &p.functions[1];
    let stmts = &root.blocks[0].statements;
    let mut projections = stmts.iter().filter_map(|s| match s {
        Statement::Assign {
            value:
                Expr {
                    kind: ExprKind::Field(base, index),
                    ty,
                },
            ..
        } => Some((&base.ty, *index, ty)),
        _ => None,
    });
    let (&Ty::Record { .. }, 0, child) = projections.next().unwrap() else {
        panic!()
    };
    assert_eq!(child, &fields[0].1);
    let (parent, 0, ty) = projections.next().unwrap() else {
        panic!()
    };
    assert_eq!(parent, child);
    assert_eq!(ty, &Ty::I64);
    assert!(projections.next().is_none());
}
#[test]
fn nested_record_constructor_source_order_and_deep_value_snapshot() {
    let p=lower_src("struct Pair{x:i64,y:i64} struct Outer{last:i64,first:Pair} #[total] fn read(a:&[i64;2])->Pair{return new Pair{x:(*a)[0],y:(*a)[1]};} #[total] fn mutate(a:&mut [i64;2])->i64{(*a)[0]=9;return 7;} fn main()->i64{let mut a:[i64;2]=[1,2];let mut v=new Outer{first:read(&a),last:mutate(&mut a)};let saved=v;v=new Outer{last:0,first:new Pair{x:0,y:0}};return saved.first.x;}").unwrap();
    let f = &p.functions[2];
    let st = &f.blocks[0].statements;
    let read = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="read"))
        .unwrap();
    let mutate = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
        .unwrap();
    assert!(read < mutate);
    let Statement::Call { dest, .. } = st[read] else {
        panic!()
    };
    let snap = st[read + 1..mutate]
        .iter()
        .find_map(|s| match s {
            Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Local(source),
                        ..
                    },
            } if *source == dest => Some(*id),
            _ => None,
        })
        .unwrap();
    assert!(!f.locals[snap].mutable);
    let v = f.locals.iter().position(|l| l.name == "v").unwrap();
    let saved = f.locals.iter().position(|l| l.name == "saved").unwrap();
    let values = st[mutate + 1..]
        .iter()
        .find_map(|s| match s {
            Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Record(values),
                        ..
                    },
            } if *id == v => Some(values),
            _ => None,
        })
        .unwrap();
    // Initializer order first, last; declaration layout last, first.
    assert_eq!(values[1].kind, ExprKind::Local(snap));
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(source),..}} if *id==saved&&*source==v)));
}
#[test]
fn helper_abi_counts_recursive_words_and_hidden_result() {
    let fields = (0..16)
        .map(|i| format!("x{i}:u8"))
        .collect::<Vec<_>>()
        .join(",");
    let prefix = format!("struct Half{{{fields}}} struct Full{{a:Half,b:Half}}");
    lower_src(&format!("{prefix} #[total] fn h(x:Full)->u8 ensures{{result==old(x).a.x0}}{{return x.a.x0;}} fn f(x:Full)->u8{{return h(x);}}")).unwrap();
    fail(
        &format!(
            "{prefix} #[total] fn h(x:Full,k:u8)->u8{{return k;}} fn f(x:Full)->u8{{return h(x,0);}}"
        ),
        "exceeds 32 flattened ABI words",
    );
    fail(
        &format!("{prefix} #[total] fn h(x:Full)->Full{{return x;}}"),
        "exceeds 32 flattened ABI words",
    );
    fail(
        &format!("{prefix} struct Over{{a:Full,b:u8}}"),
        "exceeds 32 flattened scalar words",
    );
    let values = (0..16)
        .map(|i| format!("x{i}:0"))
        .collect::<Vec<_>>()
        .join(",");
    lower_src(&format!("{prefix} #[total] fn create()->Full{{let x=new Half{{{values}}};return new Full{{a:x,b:x}};}} fn main()->u8{{return create().b.x0;}}")).unwrap();
}
#[test]
fn unused_invalid_declaration_graphs_and_unsupported_shapes_rejected() {
    for (s, n) in [
        ("struct A{x:A}", "recursive record layout"),
        ("struct A{x:B} struct B{x:A}", "recursive record layout"),
        ("struct A{x:Missing}", "unknown nominal type"),
        ("struct A{x:i8,x:bool}", "duplicate record field"),
        ("struct A{x:i8} struct A{x:u8}", "conflicting record name"),
        ("struct A{x:[[i8;1];1]}", "record fields"),
        ("struct A{x:&i8}", "record fields"),
        ("struct A{x:()}", "record fields"),
        ("enum E{A} struct R{e:E}", "record fields"),
        ("enum E{A(i64)} struct R{e:E}", "record fields"),
        (
            "struct A{x:i8} struct G<T>{a:A,v:T}",
            "generic record field",
        ),
        ("struct A{x:i8} fn f(a:[[A;1];1]){}", "arrays of records"),
        (
            "struct A{x:i8} struct B{a:A} fn f(){let mut b=new B{a:new A{x:0}};b.a.x.y=1;}",
            "non-record value",
        ),
        (
            "struct A{x:i8} struct B{a:A} fn f(x:B)->bool{return x==x;}",
            "cannot compare",
        ),
    ] {
        fail(s, n);
    }
    let mut defs = "struct A0{x:i8}".to_owned();
    for i in 1..MAX_RECORD_DEPTH {
        defs += &format!("struct A{i}{{x:A{}}}", i - 1);
    }
    lower_src(&defs).unwrap();
    defs += &format!("struct A{MAX_RECORD_DEPTH}{{x:A{}}}", MAX_RECORD_DEPTH - 1);
    fail(&defs, "exceeds depth 8");
}
#[test]
fn exact_nested_nominal_identity_constructor_and_module_aliases() {
    let prefix = "struct X{x:i64} struct Y{x:i64} struct A{child:X} struct B{child:Y}";
    for (body, needle) in [
        ("let a:A=new A{child:new Y{x:0}};", "expected Record"),
        ("let a=new A{};", "missing initializer"),
        (
            "let a=new A{child:new X{x:0},child:new X{x:1}};",
            "duplicate initializer",
        ),
        ("let a=new A{child:new X{y:0}};", "unknown field"),
        (
            "let a=new A{child:new X{x:0}};let b=a.child.y;",
            "unknown field",
        ),
        (
            "let mut a:A=new A{child:new X{x:0}};a=new B{child:new Y{x:0}};",
            "expected Record",
        ),
    ] {
        fail(&format!("{prefix} fn f(){{{body}}}"), needle);
    }
    let root=ModuleUnit{path:vec![],offset:0,file:rable_syntax::parse_module("mod types; mod outer; use crate::types::Pair; use crate::outer::Page; fn main()->i64{let x=new Page{p:new Pair{x:42},flag:true};return x.p.x;}").unwrap()};
    let types = ModuleUnit {
        path: vec!["types".into()],
        offset: 300,
        file: rable_syntax::parse_module("pub struct Pair{x:i64}").unwrap(),
    };
    let outer = ModuleUnit {
        path: vec!["outer".into()],
        offset: 500,
        file: rable_syntax::parse_module(
            "use crate::types::Pair as Inner; pub struct Page{p:Inner,flag:bool}",
        )
        .unwrap(),
    };
    let p = lower(&resolve_modules(&[root, types, outer]).unwrap()).unwrap();
    let x = p.functions[0]
        .locals
        .iter()
        .find(|l| l.name == "x")
        .unwrap();
    assert_eq!(x.ty.record_layout().unwrap().words, 2);
    assert!(
        matches!(&x.ty,Ty::Record{fields,..} if matches!(&fields[0].1,Ty::Record{name,..} if name.starts_with("__rable_module_5_types_")))
    );
}

use rable_mir::*;

fn sum(name: &str, variants: Vec<(&str, Vec<Ty>)>) -> Ty {
    Ty::Sum {
        name: name.into(),
        variants: variants.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn rejects(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?} for {src}"
    );
}

#[test]
fn exact_offsets_include_inactive_child_words_and_tags() {
    let inner = sum("Option", vec![("None", vec![]), ("Some", vec![Ty::U8])]);
    let outer = sum(
        "Result",
        vec![("Ok", vec![inner.clone()]), ("Err", vec![Ty::U16])],
    );
    let layout = outer.sum_layout().unwrap();
    assert_eq!(inner.sum_layout().unwrap().words, 2);
    assert!(inner.sum_layout().unwrap().scalar_only);
    assert!(!layout.scalar_only);
    assert_eq!(layout.words, 4);
    assert_eq!(
        layout.variants,
        vec![
            SumVariantLayout {
                fields: vec![SumFieldLayout {
                    offset: 1,
                    words: 2
                }]
            },
            SumVariantLayout {
                fields: vec![SumFieldLayout {
                    offset: 3,
                    words: 1
                }]
            },
        ]
    );
    let repeated = sum(
        "Both",
        vec![("A", vec![inner.clone()]), ("B", vec![inner.clone()])],
    );
    assert_eq!(repeated.sum_layout().unwrap().words, 5);
    let conflict = sum("Option", vec![("None", vec![]), ("Some", vec![Ty::I8])]);
    let bad = sum(
        "Both",
        vec![("A", vec![inner.clone()]), ("B", vec![conflict])],
    );
    assert!(bad.sum_layout().is_none());
    assert!(
        sum("Option", vec![("V", vec![inner.clone()])])
            .sum_layout()
            .is_none()
    );
    let record = Ty::Record {
        name: "Record".into(),
        fields: vec![("child".into(), inner.clone())],
    };
    assert!(record.record_layout().is_none());
    for child in [
        record,
        Ty::Array(Box::new(inner.clone()), 0),
        Ty::Ref {
            mutable: false,
            inner: Box::new(inner),
        },
        Ty::Enum {
            name: "UnitEnum".into(),
            variants: vec!["A".into()],
        },
    ] {
        assert!(
            sum("Rejected", vec![("V", vec![child])])
                .sum_layout()
                .is_none()
        );
    }
}

#[test]
fn direct_sum_depth_and_width_limits_count_all_nested_tags() {
    let mut t = sum("S1", vec![("V", vec![Ty::Bool])]);
    for level in 2..=MAX_SUM_DEPTH {
        t = sum(&format!("S{level}"), vec![("V", vec![t])]);
        assert_eq!(t.sum_layout().unwrap().words, level + 1);
    }
    assert!(sum("TooDeep", vec![("V", vec![t])]).sum_layout().is_none());
    // Full 32-word outer input, one additional hidden result pointer rejected.
    lower_src("enum Inner{V([u8;29])} enum Outer{A(Inner),B(u8)} #[total] fn has(x:Outer)->bool{return is_variant(x,Outer::A);}").unwrap();
    rejects(
        "enum Inner{V([u8;29])} enum Outer{A(Inner),B(u8)} #[total] fn pass(x:Outer)->Outer{return x;}",
        "exceeds 32 flattened ABI words",
    );
    lower_src("enum Inner{V([u8;28])} enum Outer{A(Inner),B(u8)} #[total] fn pass(x:Outer)->Outer{return x;}").unwrap();
    rejects(
        "enum Inner{V([u8;30])} enum Outer{A(Inner),B(u8)}",
        "exceeds 32 flattened words",
    );
}

#[test]
fn catalog_resolves_forward_cached_and_unused_dependencies_without_cycles() {
    let p = lower_src(
        "enum A{V(Z)} enum Z{Some(i16),None} #[total] fn take(x:A)->Z{return payload(x,A::V,0);}",
    )
    .unwrap();
    let outer = &p.functions[0].locals[0].ty;
    assert_eq!(outer.sum_layout().unwrap().words, 3);
    assert!(matches!(outer, Ty::Sum{variants,..} if variants[0].1[0] == p.functions[0].ret));
    for src in ["enum A{V(A)}", "enum A{V(B)} enum B{V(A)}"] {
        rejects(src, "recursive sum layout");
    }
    // Source order and sorted names cannot hide excessive depth through a cached child.
    for reversed in [false, true] {
        let name = |n: usize| {
            if reversed {
                format!("S{}", MAX_SUM_DEPTH - n)
            } else {
                format!("S{n}")
            }
        };
        let mut src = format!("enum {}{{V(u8)}}", name(MAX_SUM_DEPTH));
        for n in (1..MAX_SUM_DEPTH).rev() {
            src += &format!("enum {}{{V({})}}", name(n), name(n + 1));
        }
        lower_src(&src).unwrap();
        src += &format!("enum {}{{V({})}}", name(0), name(1));
        rejects(&src, "depth");
    }
    // Existing record DAG: 3 levels of zero-element arrays have small storage
    // but large declared metadata. The sum must preflight both inactive child trees.
    let mut src = "struct R0{value:u8}".to_owned();
    for level in 1..=3 {
        let fields = (0..15)
            .map(|i| format!("f{i}:[R{};0]", level - 1))
            .collect::<Vec<_>>()
            .join(",");
        src += &format!("struct R{level}{{value:u8,{fields}}}");
    }
    src += "enum Inner{V(R3)}";
    lower_src(&src).unwrap();
    src += "enum Outer{A(Inner),B(Inner)}";
    rejects(&src, "sum layout catalog metadata limit");
}

#[test]
fn nested_generic_instantiation_and_match_binds_exact_inner_type() {
    let src = r#"
        enum Option<T>{None,Some(T)}
        enum Result<T,E>{Ok(T),Err(E)}
        #[total] fn wrap<T>(x:T)->Result<Option<T>,u16>{return Result::<Option<T>,u16>::Ok(Option::<T>::Some(x));}
        fn main()->u8 {
            let r=wrap::<u8>(42);
            match r {
                Result::<Option<u8>,u16>::Ok(x)=>{
                    match x {Option::<u8>::None=>{return 0;},Option::<u8>::Some(v)=>{return v;}}
                },
                Result::<Option<u8>,u16>::Err(e)=>{return 0;},
            }
        }
    "#;
    let p = lower_src(src).unwrap();
    let wrapper = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_4_wrap_u8"))
        .unwrap();
    let outer = &wrapper.ret;
    assert_eq!(outer.sum_layout().unwrap().words, 4);
    let Ty::Sum { variants, .. } = outer else {
        panic!()
    };
    let inner = &variants[0].1[0];
    assert_eq!(inner.sum_layout().unwrap().words, 2);
    let main = p.functions.iter().find(|f| f.name == "main").unwrap();
    assert!(main.blocks.iter().flat_map(|b| &b.statements).any(|s| matches!(s,
        Statement::Assign{place:Place::Local(id),value:Expr{ty,kind:ExprKind::SumField{base,variant:0,field:0}}}
            if ty==inner && &base.ty==outer && main.locals[*id].ty==*inner && !main.locals[*id].mutable)));
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
    // Profile restrictions hold even with a nested exact type available.
    let defs = "enum I{Some(u8)} enum O{V(I)}";
    for (body, needle) in [
        ("struct R{v:O}", "record fields"),
        ("enum A{V([O;0])}", "requires scalar integer or bool"),
        ("fn f(x:[O;1]){}", "arrays of enums"),
        ("fn f(x:O){let r=&x;}", "enum references"),
        ("fn f(a:O,b:O)->bool{return a==b;}", "cannot compare"),
        (
            "enum E{Only} enum A{V(E)}",
            "requires scalar integer or bool",
        ),
    ] {
        rejects(&format!("{defs} {body}"), needle);
    }
}

#[test]
fn nested_nominal_identity_preserves_module_aliases() {
    let child = "pub enum Maybe<T>{None,Some(T)}";
    let project = |main: &str| {
        let units = [
            ModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_module(main).unwrap(),
            },
            ModuleUnit {
                path: vec!["a".into()],
                offset: 1000,
                file: rable_syntax::parse_module(child).unwrap(),
            },
            ModuleUnit {
                path: vec!["b".into()],
                offset: 2000,
                file: rable_syntax::parse_module(child).unwrap(),
            },
        ];
        lower(&resolve_modules(&units).unwrap())
    };
    let defs = "mod a; mod b; use crate::a::Maybe as A; use crate::a::Maybe as Alias; use crate::b::Maybe as B; enum R<T>{Ok(T)}";
    let p = project(&format!(
        "{defs} #[total] fn pass(x:R<A<u8>>)->R<Alias<u8>>{{return x;}} fn distinct(x:R<B<u8>>){{}}"
    ))
    .unwrap();
    assert_eq!(p.functions[0].locals[0].ty, p.functions[0].ret);
    assert_ne!(p.functions[0].ret, p.functions[1].locals[0].ty);
    assert!(
        project(&format!(
            "{defs} #[total] fn wrong(x:R<A<u8>>)->R<B<u8>>{{return x;}}"
        ))
        .unwrap_err()
        .iter()
        .any(|e| e.message.contains("expected Sum"))
    );
}

#[test]
fn both_sequence_profiles_remain_closed_to_nested_sum_declarations() {
    let source = include_str!("fixtures/owned_sequence_sample.rb");
    let base = rable_syntax::parse(source).unwrap();
    rable_mir::owned_sequence::lower_source(&base).unwrap();
    let nested = rable_syntax::parse(&format!(
        "{source} enum Inner{{V(u8)}} enum Outer{{V(Inner)}}"
    ))
    .unwrap();
    // Both source entry signatures reject enum declarations before the
    // nominal catalog is reached. The ordinary nested-sum route must not
    // change either profile's earlier, stricter admission rule.
    let standalone = rable_mir::owned_sequence::lower_source(&nested).unwrap_err();
    assert!(
        standalone.iter().any(|e| e
            .message
            .contains("owned sequence requires one standalone main and no enum declarations")),
        "{standalone:?}"
    );
    let module = rable_mir::owned_sequence::lower_module(&nested).unwrap_err();
    assert!(
        module.iter().any(|e| e.message.contains(
            "owned sequence module requires bounded function declarations and no enum declarations"
        )),
        "{module:?}"
    );
}

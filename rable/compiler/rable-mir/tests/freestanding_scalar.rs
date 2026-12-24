use rable_mir::*;

fn lower_src(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("fixture parses")).expect("fixture lowers")
}
fn reject(p: &Program, name: &str, needle: &str) {
    let error = freestanding_scalar_entry(p, name).unwrap_err();
    assert!(error.contains(needle), "expected {needle:?}, got {error:?}");
}
#[test]
fn each_scalar_width_and_bool_is_admitted_without_changing_parameterless_policy() {
    for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"] {
        let p = lower_src(&format!(
            "#[total] #[verified] fn entry(x:{ty})->{ty} requires {{true}} ensures {{result==old(x)}} {{return x;}}"
        ));
        let f = freestanding_scalar_entry(&p, "entry").unwrap();
        assert_eq!(f.params.len(), 1);
        assert_eq!(f.ret, f.locals[f.params[0]].ty);
        assert!(std::ptr::eq(f, &p.functions[0]));
        assert!(
            freestanding_entry(&p, "entry")
                .unwrap_err()
                .contains("parameterless")
        );
    }
    let p = lower_src("#[total] #[verified] fn entry(){}");
    assert_eq!(
        freestanding_scalar_entry(&p, "entry").unwrap().ret,
        Ty::Unit
    );
    assert!(freestanding_entry(&p, "entry").is_ok());
}
#[test]
fn exact_argument_order_and_word_count_0_to_8() {
    for n in 0..=8 {
        let ts = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"];
        let args = (0..n)
            .map(|i| format!("x{i}:{}", ts[i]))
            .collect::<Vec<_>>()
            .join(",");
        let p = lower_src(&format!("#[total] #[verified] fn entry({args}){{}}"));
        let f = freestanding_scalar_entry(&p, "entry").unwrap();
        assert_eq!(f.params.len(), n);
        for (i, &id) in f.params.iter().enumerate() {
            assert_eq!(f.locals[id].name, format!("x{i}"));
        }
    }
    let p = lower_src(
        "#[total] #[verified] fn entry(a:i8,b:i16,c:i32,d:i64,e:u8,f:u16,g:u32,h:u64,i:bool){}",
    );
    reject(&p, "entry", "at most 8");
}
#[test]
fn unsupported_source_parameter_and_result_shapes() {
    for src in [
        "#[total] #[verified] fn entry(x:()){}",
        "#[total] #[verified] fn entry(x:[i64;0]){}",
        "#[total] #[verified] fn entry(x:[i64;1]){}",
        "struct S{x:i64} #[total] #[verified] fn entry(x:S){}",
        "enum S{A} #[total] #[verified] fn entry(x:S){}",
        "enum S{A(i64)} #[total] #[verified] fn entry(x:S){}",
        "#[total] #[verified] fn entry(x:&[i64;1]){}",
        "#[total] #[verified] fn entry(x:&mut [i64;1]){}",
        "#[total] #[verified] fn entry(x:&[i64]){}",
    ] {
        let p = lower_src(src);
        reject(&p, "entry", "parameter must be scalar integer or bool");
    }
    let p = lower_src("#[total] #[verified] fn entry(mut x:i64){}");
    reject(&p, "entry", "parameter must be immutable");
    for src in [
        "#[total] #[verified] fn entry(x:i64)->[i64;1]{return [x];}",
        "struct S{x:i64} #[total] #[verified] fn entry(x:i64)->S{return new S{x:x};}",
        "enum S{A} #[total] #[verified] fn entry(x:i64)->S{return S::A;}",
        "enum S{A(i64)} #[total] #[verified] fn entry(x:i64)->S{return S::A(x);}",
    ] {
        reject(
            &lower_src(src),
            "entry",
            "unsupported freestanding entry result type",
        );
    }
}
#[test]
fn closed_contract_and_explicit_entry_attributes_are_mandatory() {
    for attrs in ["", "#[total]", "#[verified]"] {
        let p = lower_src(&format!("{attrs} fn entry(x:bool)->bool{{return x;}}"));
        reject(&p, "entry", "explicit #[total] and #[verified]");
    }
    for condition in ["false", "true&&true", "x==x", "!false", "x>=0"] {
        let p = lower_src(&format!(
            "#[total] #[verified] fn entry(x:i64)->i64 requires{{{condition}}}{{return x;}}"
        ));
        reject(&p, "entry", "literal-true");
    }
    let p = lower_src(
        "#[total] #[verified] fn entry(x:i64)->i64 requires{true} requires{true} {return x;}",
    );
    assert!(freestanding_scalar_entry(&p, "entry").is_ok());
    reject(&p, "missing", "missing");
}
#[test]
fn malformed_direct_mir_parameter_ids_types_entry_block_and_contract_fail_closed() {
    let valid =
        lower_src("#[total] #[verified] fn entry(x:i64,y:bool)->i64 requires{true} {return x;}");
    let mut p = valid.clone();
    p.functions[0].params[0] = usize::MAX;
    reject(&p, "entry", "out of range");
    let mut p = valid.clone();
    p.functions[0].params[1] = p.functions[0].params[0];
    reject(&p, "entry", "duplicate parameter local index");
    let mut p = valid.clone();
    let x = p.functions[0].params[0];
    p.functions[0].locals[x].mutable = true;
    reject(&p, "entry", "immutable");
    for ty in [
        Ty::Unit,
        Ty::Slice(Box::new(Ty::I64)),
        Ty::Array(Box::new(Ty::I64), 0),
        Ty::Ref {
            mutable: true,
            inner: Box::new(Ty::I64),
        },
        Ty::Enum {
            name: "S".into(),
            variants: vec!["A".into()],
        },
    ] {
        let mut p = valid.clone();
        p.functions[0].locals[x].ty = ty;
        reject(&p, "entry", "scalar integer or bool");
    }
    let mut p = valid.clone();
    p.functions[0].entry = usize::MAX;
    reject(&p, "entry", "invalid initial block");
    let mut p = valid.clone();
    p.functions[0].blocks.clear();
    reject(&p, "entry", "invalid initial block");
    let mut p = valid.clone();
    p.functions[0].requires[0].ty = Ty::U8;
    reject(&p, "entry", "literal-true");
    let mut p = valid.clone();
    p.functions[0].ret = Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::I64),
    };
    reject(&p, "entry", "unsupported freestanding entry result type");
    let mut p = valid.clone();
    p.functions.push(p.functions[0].clone());
    reject(&p, "entry", "unique");
}
#[test]
fn reserved_generated_names_and_non_source_identifiers_are_not_external_entries() {
    let mut p = lower_src("#[total] #[verified] fn entry(x:i64)->i64{return x;}");
    for name in [
        "",
        "1start",
        "space here",
        "x::y",
        "é",
        "fn",
        "i64",
        "mod",
        "__rable_module_1_a_1_f",
        "__rable_mono_fn_1_f_i64",
        "x(){} fn y",
    ] {
        p.functions[0].name = name.into();
        reject(&p, name, "valid source identifier");
    }
    let child =
        rable_syntax::parse_module("#[total] #[verified] pub fn compute(x:i64)->i64{return x;}")
            .unwrap();
    let root=rable_syntax::parse_module("mod child; use crate::child::compute; #[total] #[verified] fn entry(x:i64)->i64{return compute(x);}").unwrap();
    let flat = resolve_modules(&[
        ModuleUnit {
            path: vec![],
            file: root,
            offset: 0,
        },
        ModuleUnit {
            path: vec!["child".into()],
            file: child,
            offset: 250,
        },
    ])
    .unwrap();
    let p = lower(&flat).unwrap();
    let generated = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_module_"))
        .unwrap();
    reject(&p, &generated.name, "valid source identifier");
    reject(&p, "compute", "missing");
    assert!(freestanding_scalar_entry(&p, "entry").is_ok());
}

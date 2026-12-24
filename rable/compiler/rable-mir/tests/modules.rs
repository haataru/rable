use rable_mir::{ModuleUnit, lower, resolve_modules};
use rable_syntax::{ExprKind, StmtKind, Type};

fn unit(path: &[&str], source: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|x| x.to_string()).collect(),
        file: rable_syntax::parse_module(source).expect("fixture parses"),
        offset,
    }
}
fn fail(units: &[ModuleUnit], needle: &str) {
    let errors = resolve_modules(units).unwrap_err();
    assert!(
        errors.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn same_private_names_remain_distinct_and_root_keeps_ordinary_main() {
    let root = unit(
        &[],
        "mod a; mod b; use crate::a::value as av; use crate::b::value as bv; fn main()->i64{return av()+bv();}",
        0,
    );
    let a = unit(
        &["a"],
        "#[total] fn private()->i64{return 1;} #[total] pub fn value()->i64{return private();} #[total] #[verified] pub fn main()->i64{return 10;}",
        200,
    );
    let b = unit(
        &["b"],
        "#[total] fn private()->i64{return 2;} #[total] pub fn value()->i64{return private();}",
        400,
    );
    let units = vec![b, root, a];
    let flat = resolve_modules(&units).unwrap();
    assert_eq!(flat.functions[0].name, "main");
    assert_eq!(flat.functions.len(), 6);
    let names = flat
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names.len(), 6);
    assert!(names.contains("__rable_module_1_a_7_private"));
    assert!(names.contains("__rable_module_1_b_7_private"));
    assert!(names.contains("__rable_module_1_a_4_main"));
    let mir = lower(&flat).unwrap();
    assert_eq!(mir.functions.len(), 6);
    assert!(rable_mir::freestanding_entry(&mir, "__rable_module_1_a_4_main").is_err());
    let reversed: Vec<_> = units.into_iter().rev().collect();
    assert_eq!(flat, resolve_modules(&reversed).unwrap());
}

#[test]
fn nested_aliases_generic_records_functions_sums_and_contracts() {
    let root = unit(
        &[],
        "mod outer; use crate::outer::inner::Box as Wrap; use crate::outer::inner::read as get; use crate::outer::inner::State as S; use crate::outer::inner::convert; fn main()->i64{let w:Wrap<i64> =new Wrap<i64>{value:42};let s:S=convert(get::<i64>(w));match s {S::Empty=>{return 0;},S::Number(value)=>{return value;}}}",
        0,
    );
    let outer = unit(&["outer"], "mod inner;", 500);
    let inner = unit(
        &["outer", "inner"],
        "pub struct Box<T>{value:T} pub enum State{Empty,Number(i64)} #[total] pub fn read<T>(x:Box<T>)->T ensures{result==old(x).value}{return x.value;} #[total] pub fn convert(x:i64)->State ensures{is_variant(result,State::Number)&&payload(result,State::Number,0)==old(x)}{return State::Number(x);}",
        600,
    );
    let flat = resolve_modules(&[inner, root, outer]).unwrap();
    let record = flat.structs.first().unwrap();
    assert_eq!(record.generics, ["__rable_module_binder_0_T"]);
    assert_eq!(record.fields[0].name, "value");
    assert_eq!(
        record.fields[0].ty,
        Type::Named(record.generics[0].clone(), vec![])
    );
    let main = &flat.functions[0];
    let StmtKind::Let {
        name,
        ty: Some(Type::Named(n, _)),
        value,
        ..
    } = &main.body[0].kind
    else {
        panic!()
    };
    assert_eq!(name, "w");
    assert_eq!(n, &record.name);
    assert!(matches!(&value.kind,ExprKind::Record{name,..} if name==n));
    let StmtKind::Match { arms, .. } = &main.body[2].kind else {
        panic!()
    };
    assert_eq!(arms[1].enum_name, flat.enums[0].name);
    assert_eq!(arms[1].bindings, ["value"]);
    let mir = lower(&flat).unwrap();
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name.starts_with("__rable_mono_") && f.name.contains("read"))
    );
}

#[test]
fn generic_parameter_shadows_imported_type_but_value_names_are_never_rewritten() {
    let root = unit(
        &[],
        "mod a; use crate::a::Thing as T; use crate::a::f; #[total] fn id<T>(f:T)->T ensures{result==old(f)}{return f;} fn main()->i64{let f:i64=41;let t:T=new T{n:f};return id::<i64>(t.n)+f();}",
        0,
    );
    let child = unit(
        &["a"],
        "pub struct Thing{n:i64} #[total] pub fn f()->i64{return 1;}",
        500,
    );
    let flat = resolve_modules(&[root, child]).unwrap();
    assert_eq!(flat.functions[0].params[0].name, "f");
    assert_eq!(
        flat.functions[0].params[0].ty,
        Type::Named(flat.functions[0].generics[0].clone(), vec![])
    );
    assert!(
        matches!(&flat.functions[0].body[0].kind,StmtKind::Return(Some(e)) if e.kind==ExprKind::Var("f".into()))
    );
    lower(&flat).unwrap();
}

#[test]
fn visibility_import_conflicts_and_no_implicit_access() {
    let child = || {
        unit(
            &["a"],
            "#[total] fn secret()->i64{return 1;} #[total] pub fn value()->i64{return secret();}",
            200,
        )
    };
    for (source, needle) in [
        (
            "mod a; use crate::a::secret; fn main()->i64{return secret();}",
            "private",
        ),
        ("mod a; use crate::a::absent;", "unknown imported symbol"),
        ("mod a; use crate::a::value as a;", "import alias"),
        (
            "mod a; use crate::a::value; use crate::a::value;",
            "import alias",
        ),
        ("mod a; use crate::a::value; fn value(){}", "import alias"),
        ("mod a; fn main()->i64{return value();}", "unknown symbol"),
        (
            "mod a; use crate::a::value; fn main()->i64{return value::X();}",
            "wrong declaration kind",
        ),
    ] {
        fail(&[unit(&[], source, 0), child()], needle);
    }
    // Catalog has declarations, not aliases; imports do not re-export.
    fail(
        &[
            unit(&[], "mod a; mod b; use crate::a::value;", 0),
            unit(&["a"], "use crate::b::value;", 100),
            unit(&["b"], "#[total] pub fn value()->i64{return 0;}", 200),
        ],
        "unknown imported symbol",
    );
    fail(
        &[
            unit(&[], "mod a; mod b; fn secret(){}", 0),
            unit(&["a"], "use crate::secret;", 100),
            unit(&["b"], "", 200),
        ],
        "private",
    );
}

#[test]
fn closed_module_tree_mangling_is_length_delimited_and_deterministic() {
    let root = unit(&[], "mod ab_c; mod ab; mod a;", 0);
    let x = unit(&["ab_c"], "fn d(){}", 100);
    let y = unit(&["ab"], "fn c_d(){}", 200);
    let z = unit(&["a"], "mod b;", 300);
    let zz = unit(&["a", "b"], "fn c_d(){}", 400);
    let flat = resolve_modules(&[zz, x, root, z, y]).unwrap();
    let names = flat
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names.len(), 3);
    assert!(names.contains("__rable_module_4_ab_c_1_d"));
    assert!(names.contains("__rable_module_2_ab_3_c_d"));
    assert!(names.contains("__rable_module_1_a_1_b_3_c_d"));
    fail(&[unit(&[], "mod a;", 0)], "missing child");
    fail(
        &[unit(&[], "", 0), unit(&["a"], "", 100)],
        "undeclared child",
    );
    fail(
        &[unit(&[], "mod a; mod a;", 0), unit(&["a"], "", 100)],
        "duplicate child",
    );
    fail(
        &[unit(&[], "mod a; fn a(){}", 0), unit(&["a"], "", 100)],
        "conflicting declaration",
    );
    fail(&[unit(&[], "", 0), unit(&[], "", 1)], "duplicate module");
}

#[test]
fn all_resolved_spans_shift_and_errors_remain_source_mapped() {
    let root = unit(&[], "mod a;", 0);
    let child = unit(
        &["a"],
        "#[total] fn f(x:i64)->i64 requires{x>=0} ensures{result>=old(x)}{let y=x; if y==0{return x;}else{return y;}}",
        1234,
    );
    let original = child.file.program.functions[0].clone();
    let flat = resolve_modules(&[root, child]).unwrap();
    let f = &flat.functions[0];
    let check = |old: rable_syntax::Span, new: rable_syntax::Span| {
        assert_eq!(new.start, old.start + 1234);
        assert_eq!(new.end, old.end + 1234);
    };
    check(original.span, f.span);
    check(original.params[0].span, f.params[0].span);
    check(original.requires[0].span, f.requires[0].span);
    check(original.ensures[0].span, f.ensures[0].span);
    check(original.body[1].span, f.body[1].span);
    let StmtKind::If {
        condition,
        then_body,
        else_body,
    } = &f.body[1].kind
    else {
        panic!()
    };
    let StmtKind::If {
        condition: oc,
        then_body: ot,
        else_body: oe,
    } = &original.body[1].kind
    else {
        panic!()
    };
    check(oc.span, condition.span);
    check(ot[0].span, then_body[0].span);
    check(oe[0].span, else_body[0].span);
    let child = unit(&["a"], "fn f()->i64{return missing();}", 700);
    let local_span = match &child.file.program.functions[0].body[0].kind {
        StmtKind::Return(Some(e)) => e.span,
        _ => panic!(),
    };
    let errs = resolve_modules(&[unit(&[], "mod a;", 0), child]).unwrap_err();
    assert_eq!(errs[0].span.start, 700 + local_span.start);
    let child = unit(&["a"], "fn f()->bool{return 42;}", 800);
    let flat = resolve_modules(&[unit(&[], "mod a;", 0), child]).unwrap();
    assert!(lower(&flat).unwrap_err()[0].span.start >= 800);
    fail(&[unit(&[], "fn f(){}", usize::MAX)], "span offset overflow");
}

#[test]
fn direct_ast_api_rejects_reserved_names_even_unreachable() {
    let mut u = unit(&[], "fn main(){if false{let x=0;}}", 0);
    let StmtKind::If { then_body, .. } = &mut u.file.program.functions[0].body[0].kind else {
        panic!()
    };
    let StmtKind::Let { name, .. } = &mut then_body[0].kind else {
        panic!()
    };
    *name = "__rable_module_1_a_1_x".into();
    fail(&[u], "reserved compiler prefix");
    let mut u = unit(&[], "", 0);
    u.file.public.insert("absent".into());
    fail(&[u], "does not exist");
}

#[test]
fn root_nominal_aliases_cannot_be_captured_by_flattened_type_binders() {
    let root = unit(
        &[],
        "mod child; pub struct T{value:i64} pub enum E{Ready} use crate::child::select; fn main()->i64{let r:T=new T{value:1};return select::<i64,bool>(r,E::Ready,42,true);}",
        0,
    );
    let child = unit(
        &["child"],
        "use crate::T as Alias; use crate::E as Choice; #[total] pub fn select<T,E>(x:Alias,c:Choice,y:T,b:E)->T ensures{is_variant(c,Choice::Ready)}{return y;}",
        500,
    );
    let flat = resolve_modules(&[root, child]).unwrap();
    let f = &flat.functions[1];
    assert_eq!(
        f.generics,
        ["__rable_module_binder_0_T", "__rable_module_binder_1_E"]
    );
    assert_eq!(f.params[0].ty, Type::Named("T".into(), vec![]));
    assert_eq!(f.params[1].ty, Type::Named("E".into(), vec![]));
    assert_eq!(f.params[2].ty, Type::Named(f.generics[0].clone(), vec![]));
    assert_eq!(f.params[3].ty, Type::Named(f.generics[1].clone(), vec![]));
    lower(&flat).unwrap();
}

#[test]
fn bound_scalar_names_shadow_enum_and_record_constructor_paths() {
    let child = || {
        unit(
            &["child"],
            "pub enum State{Ready,Some(i64)} pub struct Record{value:i64}",
            500,
        )
    };
    for expr in [
        "let x= T::Ready;",
        "let x= T::Some(1);",
        "let x= is_variant(v,T::Ready);",
        "let x= payload(v,T::Some,0);",
        "match v {T::Ready=>{}}",
    ] {
        let source = format!(
            "mod child; use crate::child::State as T; #[total] fn f<T>(v:T){{{expr} return;}}"
        );
        fail(
            &[unit(&[], &source, 0), child()],
            "bound scalar type parameter 'T'",
        );
    }
    fail(
        &[
            unit(
                &[],
                "mod child; use crate::child::Record as T; #[total] fn f<T>(){let x=new T{value:1};return;}",
                0,
            ),
            child(),
        ],
        "bound scalar type parameter 'T'",
    );
}

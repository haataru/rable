use rable_mir::*;
use std::collections::BTreeSet;

fn lower_src(source: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(source).expect("fixture parses"))
}
fn fail(source: &str, needle: &str) {
    let d = lower_src(source).unwrap_err();
    assert!(
        d.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {d:?} in {source}"
    );
}
const OPTION: &str = "enum Option<T>{None,Some(T)}";
const RESULT: &str = "enum Result<T,E>{Ok(T),Err(E)}";

#[test]
fn option_specializes_constructor_payload_old_and_exhaustive_match() {
    let source = format!(
        "{OPTION} #[total] fn unwrap<T>(x:Option<T>,default:T)->T ensures{{!is_variant(old(x),Option::<T>::Some)||result==payload(old(x),Option::<T>::Some,0)}}{{match x{{Option::<T>::None=>{{return default;}},Option::<T>::Some(value)=>{{return value;}}}}}} fn main()->bool{{return unwrap::<i8>(Option::<i8>::Some(-7),0)==-7&&unwrap::<u64>(Option::<u64>::None,42)==42;}}"
    );
    let p = lower_src(&source).unwrap();
    let identities = p
        .functions
        .iter()
        .filter(|f| f.name.starts_with("__rable_mono_fn_"))
        .collect::<Vec<_>>();
    assert_eq!(identities.len(), 2);
    let mut nominal_names = BTreeSet::new();
    for f in identities {
        let Ty::Sum { name, variants } = &f.locals[0].ty else {
            panic!()
        };
        assert!(name.starts_with("__rable_mono_enum_6_Option_"));
        assert_eq!(variants[0], ("None".into(), vec![]));
        assert_eq!(variants[1], ("Some".into(), vec![f.ret.clone()]));
        nominal_names.insert(name);
        let ExprKind::Binary(BinOp::Or, _, right) = &f.ensures[0].kind else {
            panic!()
        };
        let ExprKind::Binary(BinOp::Eq, _, payload) = &right.kind else {
            panic!()
        };
        assert!(
            matches!(&payload.kind,ExprKind::SumField{base,variant:1,field:0} if base.kind==ExprKind::Old(0)&&base.ty==f.locals[0].ty)
        );
        assert!(
            f.blocks
                .iter()
                .any(|b| matches!(&b.terminator, Terminator::Unreachable))
        );
    }
    assert_eq!(nominal_names.len(), 2);
}
#[test]
fn result_concrete_args_and_same_layout_phantom_identity() {
    let p=lower_src(&format!("{RESULT} #[total] fn wrap<T,E>(v:T)->Result<T,E> ensures{{is_variant(result,Result::<T,E>::Ok)&&payload(result,Result::<T,E>::Ok,0)==old(v)}}{{return Result::<T,E>::Ok(v);}} fn main()->bool{{let a=wrap::<i8,bool>(-2);let b=wrap::<u64,i16>(42);return payload(a,Result::<i8,bool>::Ok,0)==-2&&payload(b,Result::<u64,i16>::Ok,0)==42;}}")).unwrap();
    let instances = p
        .functions
        .iter()
        .filter(|f| f.name.starts_with("__rable_mono_fn_"))
        .collect::<Vec<_>>();
    assert_eq!(instances.len(), 2);
    assert_ne!(instances[0].ret, instances[1].ret);
    let p=lower_src("enum State<T>{Idle,Active} fn f(a:State<i8>,b:State<u8>)->bool{return a==State::<i8>::Active && b==State::<u8>::Idle;}").unwrap();
    let f = &p.functions[0];
    let (
        Ty::Enum {
            name: a,
            variants: av,
        },
        Ty::Enum {
            name: b,
            variants: bv,
        },
    ) = (&f.locals[0].ty, &f.locals[1].ty)
    else {
        panic!()
    };
    assert_eq!(av, bv);
    assert_ne!(a, b);
    fail(
        "enum Phantom<T>{A(bool)} fn f(x:Phantom<i8>,y:Phantom<u8>)->bool{return x==y;}",
        "expected Sum",
    );
    fail(
        "enum State<T>{A} fn f(x:State<i8>,y:State<u8>)->bool{return x==y;}",
        "expected Enum",
    );
}
#[test]
fn unused_templates_and_type_argument_errors_fail_closed() {
    lower_src("enum U<T>{A} enum O<T>{None,Some(T)} fn main()->i64{return 1;}").unwrap();
    for (s, needle) in [
        ("enum E<T,T>{A(T)}", "duplicate generic parameter"),
        ("enum E<A,B,C,D,F>{A(A)}", "1..=4"),
        ("enum E<T>{A(U)}", "exact bound type parameter"),
        ("enum E<T>{A(E<T>)}", "generic enum payload"),
        ("enum E<T>{A([T;2])}", "generic enum payload"),
        ("enum E<T>{A(&T)}", "generic enum payload"),
        ("enum E<T>{A(T),A}", "duplicate enum variant"),
        ("enum E<T>{}", "1..=16"),
        ("enum E<T>{A} struct E{x:i64}", "conflicting enum name"),
        (
            "enum O<T>{None,Some(T)} fn f(x:O){}",
            "requires 1 explicit scalar type arguments",
        ),
        (
            "enum O<T>{None,Some(T)} fn f(x:O<()>){}",
            "concrete scalar integer or bool",
        ),
        (
            "enum O<T>{None,Some(T)} fn f(x:O<i8,u8>){}",
            "requires 1 explicit",
        ),
        (
            "enum O<T>{None,Some(T)} fn f(){let x=O::None;}",
            "requires 1 explicit",
        ),
        (
            "enum O<T>{None,Some(T)} fn f(){let x=O::Some(1);}",
            "requires 1 explicit",
        ),
        (
            "enum O{None} fn f(){let x=O::<i64>::None;}",
            "non-generic enum",
        ),
        (
            "enum O<T>{Some(T)} fn f<T>(){let x=O::<bool>::Some(true,false);}",
            "requires 1 payload fields",
        ),
        (
            "enum O<T>{Some(T)} fn f<T>(){let x=O::<T>::None;}",
            "unknown variant",
        ),
        (
            "enum O<T>{Some(T)} fn f<T>(x:O<T>)->T{return payload(x,O::<T>::Some,1);}",
            "out of range",
        ),
    ] {
        fail(s, needle);
    }
    let fields = (0..16).map(|_| "T").collect::<Vec<_>>().join(",");
    fail(
        &format!("enum E<T>{{A({fields})}}"),
        "at most 15 total payload slots",
    );
}
#[test]
fn wrong_specialization_even_same_physical_shape_rejects() {
    for (s, needle) in [
        ("let x:Option<i8> =Option::<u8>::Some(1);", "expected Sum"),
        ("let x:Option<i8> =Option::<i8>::Some(true);", "expected I8"),
        (
            "let x=Option::<i8>::Some(1,2);",
            "requires 1 payload fields",
        ),
        ("let x=Option::<i8>::Some;", "requires 1 payload fields"),
        ("let x=Option::<i8>::None(1);", "unit variant"),
        (
            "let x=Option::<i8>::Some(1);let bad=payload(x,Option::<u8>::Some,0);",
            "expected enum",
        ),
        (
            "let x=Option::<i8>::Some(1);let bad=is_variant(x,Option::<u8>::Some);",
            "expected enum",
        ),
        (
            "let x=Option::<i8>::Some(1);match x{Option::<u8>::None=>{},Option::<u8>::Some(v)=>{}}",
            "expected enum",
        ),
        (
            "let x=Option::<i8>::Some(1);match x{Option::<i8>::None=>{},Option::<u8>::Some(v)=>{}}",
            "same nominal enum specialization",
        ),
        (
            "let x=Option::<i8>::Some(1);match x{Option::<i8>::None=>{}}",
            "nonexhaustive",
        ),
    ] {
        fail(&format!("{OPTION} fn f(){{{s}}}"), needle);
    }
}
#[test]
fn nominal_instance_budget_is_bounded_and_reuses_same_specialization() {
    let scalars = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"];
    let mut s = "enum E<A,B,C>{V(A,B,C)}".to_string();
    let mut n = 0;
    'outer: for a in scalars {
        for b in scalars {
            for c in scalars {
                if n == 256 {
                    break 'outer;
                }
                s += &format!("fn f{n}(x:E<{a},{b},{c}>){{}}");
                n += 1;
            }
        }
    }
    s += "fn reuse(x:E<i8,i8,i8>){}";
    lower_src(&s).unwrap();
    s += "fn extra(x:E<bool,bool,bool>){}";
    fail(&s, "generic nominal monomorphization limit 256");
}
#[test]
fn imported_aliases_in_generic_constructors_patterns_and_contracts() {
    let root=ModuleUnit{path:vec![],offset:0,file:rable_syntax::parse_module("mod types; mod helpers; use crate::types::Option as Maybe; use crate::helpers::unwrap; fn main()->i64{return unwrap::<i64>(Maybe::<i64>::Some(42));}").unwrap()};
    let types = ModuleUnit {
        path: vec!["types".into()],
        offset: 300,
        file: rable_syntax::parse_module("pub enum Option<T>{None,Some(T)}").unwrap(),
    };
    let helpers=ModuleUnit{path:vec!["helpers".into()],offset:400,file:rable_syntax::parse_module("use crate::types::Option as Value; #[total] pub fn unwrap<T>(x:Value<T>)->T requires{is_variant(x,Value::<T>::Some)} ensures{result==payload(old(x),Value::<T>::Some,0)}{match x{Value::<T>::None=>{return payload(x,Value::<T>::Some,0);},Value::<T>::Some(v)=>{return v;}}}").unwrap()};
    let flat = resolve_modules(&[root, types, helpers]).unwrap();
    let p = lower(&flat).unwrap();
    assert!(p.functions.iter().any(
        |f| f.name.starts_with("__rable_mono_fn_") && matches!(f.locals[0].ty, Ty::Sum { .. })
    ));
}

#[test]
fn unused_generic_matches_reject_definitely_incompatible_scalar_arms() {
    fail(
        "enum Maybe<T>{None,Some(T)} #[total] fn invalid<T>(x:Maybe<T>)->i64 {match x{Maybe::<i64>::None=>{return 0;},Maybe::<u64>::Some(v)=>{return 1;},}} fn main()->i64{return 0;}",
        "same nominal enum specialization",
    );
    // The first unresolved arm does not hide a conflict between two
    // later explicit scalar instances.
    fail(
        "enum Many<T>{Empty,One(T),Two(T)} fn invalid<T>(x:Many<T>)->i64{match x{Many::<T>::Empty=>{return 0;},Many::<i64>::One(v)=>{return 1;},Many::<u64>::Two(v)=>{return 2;},}}",
        "same nominal enum specialization",
    );
    // Bound parameters can agree at a real specialization. Structural
    // checking cannot reject T vs a literal scalar or two distinct
    // binders solely because their spellings differ.
    for source in [
        "enum Maybe<T>{None,Some(T)} #[total] fn f<T>(x:Maybe<T>)->i64{match x{Maybe::<T>::None=>{return 0;},Maybe::<i64>::Some(v)=>{return 1;},}} fn main()->i64{return f::<i64>(Maybe::<i64>::Some(7));}",
        "enum Maybe<T>{None,Some(T)} #[total] fn f<A,B>(x:Maybe<A>)->i64{match x{Maybe::<A>::None=>{return 0;},Maybe::<B>::Some(v)=>{return 1;},}} fn main()->i64{return f::<u64,u64>(Maybe::<u64>::None);}",
        "enum Maybe<T>{None,Some(T)} fn unused<T>(x:Maybe<T>)->i64{match x{Maybe::<i64>::None=>{return 0;},Maybe::<i64>::Some(v)=>{return 1;},}}",
    ] {
        lower_src(source).unwrap();
    }
}

#[test]
fn flat_ast_enum_paths_cannot_capture_bound_scalar_type_names() {
    fail(
        "enum Choice<T>{Value(T)} #[total] fn f<Choice>(x:Choice)->i64 {let y=Choice::<i64>::Value(1);return 0;} fn main()->i64{return f::<i64>(0);}",
        "bound scalar type parameter",
    );
    // Bound parameters remain legal as explicitly typed enum arguments.
    lower_src("enum Choice<T>{Value(T)} #[total] fn f<A>(x:A)->Choice<A>{return Choice::<A>::Value(x);} fn main()->i64{return payload(f::<i64>(42),Choice::<i64>::Value,0);}").unwrap();
}

use rable_mir::{Program, RawModuleUnit, Statement, lower, resolve_project_modules};
use rable_syntax::{Diagnostic, parse_project_module};

fn compile(parts: &[(&str, &str, usize)]) -> Result<Program, Vec<Diagnostic>> {
    let mut units = Vec::new();
    for &(path, src, offset) in parts {
        units.push(RawModuleUnit {
            path: path
                .split('.')
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect(),
            file: parse_project_module(src)?,
            offset,
        });
    }
    lower(&resolve_project_modules(units)?)
}

fn rejects(src: &str, reason: &str) {
    let err = compile(&[("", src, 0)]).unwrap_err();
    assert!(
        err.iter().any(|e| e.message.contains(reason)),
        "expected {reason}: {err:?}"
    );
}
const T: &str = "trait T{fn f(self:Self)->u64;}";
const A: &str = "trait A{fn f(self:Self)->u64;}";
const I: &str = "impl T for u64{#[total] fn f(self:u64)->u64{return self;}}";
const WRAP: &str = "#[total] fn wrap<X:T>(x:X)->u64{return <X as T>::f(x);}";

#[test]
fn unused_bound_template_does_not_consult_fake_i64_or_require_any_implementer() {
    let src = format!(
        "{T} {WRAP} #[total] fn forward<Y:T>(x:Y)->u64{{return wrap::<Y>(x);}} fn main()->u64{{return 0;}}"
    );
    let p = compile(&[("", &src, 0)]).unwrap();
    assert_eq!(p.functions.len(), 1);
    let no_impl = format!("{src} fn use_it()->u64{{return wrap::<u64>(1);}}");
    rejects(&no_impl, "does not implement required trait bound");
    let record_only = format!(
        "{T} struct Record{{n:u64}} impl T for Record{{#[total] fn f(self:Record)->u64{{return self.n;}}}} {WRAP} fn main()->u64{{let x:Record=new Record{{n:42}};return wrap::<Record>(x);}}"
    );
    let p = compile(&[("", &record_only, 0)]).unwrap();
    assert_eq!(p.functions.len(), 3);
}

#[test]
fn unused_symbolic_errors_and_wrong_forwarding_are_rejected() {
    for (body, reason) in [
        (
            "#[total] fn bad<X:T>(x:X)->u64{return <X as T>::missing(x);}",
            "unknown trait member",
        ),
        (
            "#[total] fn bad<X:T>(x:X)->u64{return <X as T>::f();}",
            "expects 1 arguments",
        ),
        (
            "#[total] fn bad<X:T>(x:X)->u64{return <X as T>::f(unknown);}",
            "unknown",
        ),
        (
            "#[total] fn bad<X:T>(x:X)->u64{return <X as A>::f(x);}",
            "exact declared trait bound",
        ),
        (
            "#[total] fn bad<X:T>(x:X)->u64 ensures{result==<X as T>::f(x)}{return 0;}",
            "runtime code",
        ),
        (
            "#[total] fn bad<X:A>(x:X)->u64{return wrap::<X>(x);}",
            "same declared trait bound",
        ),
        (
            "#[total] fn bad<X>(x:X)->u64{return wrap::<X>(x);}",
            "same declared trait bound",
        ),
        (
            "#[total] fn bad<X:T>(x:X)->u64{return wrap::<u64>(1);}",
            "does not implement required trait bound",
        ),
        (
            "#[total] fn bad<X:T,Y>(x:X)->u64{return 0;}",
            "one trait bound per",
        ),
        (
            "#[total] fn bad<X:T,const N:u64>(x:X)->u64{return N;}",
            "no const",
        ),
        ("fn bad<X:T>(x:X)->u64{return 0;}", "requires #[total]"),
        (
            "#[total] fn bad<X:T>(x:&X)->u64{return 0;}",
            "ordinary copied values",
        ),
        (
            "#[total] fn bad<X:Missing>(x:X)->u64{return 0;}",
            "unknown symbol",
        ),
    ] {
        rejects(&format!("{T} {A} {WRAP} {body}"), reason);
    }
    assert!(rable_syntax::parse(&format!("{T} {WRAP}")).is_err());
    assert!(
        rable_syntax::parse_module(WRAP).unwrap_err()[0]
            .message
            .contains("ordinary project resolution")
    );
}

#[test]
fn actual_membership_includes_phantom_parameters_and_exact_type_identity() {
    let src = format!("{T} {I} #[total] fn phantom<X:T>()->u64{{return 42;}}");
    for ty in ["i64", "bool", "[u8;2]", "Marker"] {
        rejects(
            &format!("{src} struct Marker{{n:u64}} fn main()->u64{{return phantom::<{ty}>();}}"),
            "does not implement required trait bound",
        );
    }
    compile(&[(
        "",
        &format!("{src} fn main()->u64{{return phantom::<u64>();}}"),
        0,
    )])
    .unwrap();
    let wrong = format!("{T} {I} {WRAP} fn main()->u64{{return wrap::<u64>(true);}}");
    rejects(&wrong, "expected U64");
}

#[test]
fn concrete_bound_call_and_forwarding_preserve_ordinary_mir() {
    let src = format!(
        "{T} {I} {WRAP} #[total] fn forward<Y:T>(x:Y)->u64{{return wrap::<Y>(x);}} fn main()->u64{{return forward::<u64>(42);}}"
    );
    let mut a = compile(&[("", &src, 0)]).unwrap();
    let method = a
        .functions
        .iter()
        .find(|f| f.name.contains("__rable_trait_method_"))
        .unwrap()
        .name
        .clone();
    let wrap = a
        .functions
        .iter()
        .find(|f| f.name.contains("mono_fn_4_wrap"))
        .unwrap()
        .name
        .clone();
    let forward = a
        .functions
        .iter()
        .find(|f| f.name.contains("mono_fn_7_forward"))
        .unwrap()
        .name
        .clone();
    // Use explicit generic helpers so existing mono name framing remains.
    let baseline = format!(
        "#[total] fn {method}(self:u64)->u64{{return self;}} #[total] fn wrap<X>(x:X)->u64{{return {method}(x);}} #[total] fn forward<Y>(x:Y)->u64{{return wrap::<Y>(x);}} fn main()->u64{{return forward::<u64>(42);}}"
    );
    let mut b = compile(&[("", &baseline, 0)]).unwrap();
    assert!(b.functions.iter().any(|f| f.name == wrap));
    assert!(b.functions.iter().any(|f| f.name == forward));
    for program in [&mut a, &mut b] {
        program.functions.sort_by(|a, b| a.name.cmp(&b.name));
        for f in &mut program.functions {
            for block in &mut f.blocks {
                for s in &mut block.statements {
                    if let Statement::Check { span, .. } = s {
                        *span = Default::default();
                    }
                }
            }
        }
    }
    assert_eq!(a, b);
}

#[test]
fn canonical_bound_identity_uses_aliases_not_same_spelled_traits() {
    let child = "pub trait Pick{fn pick(self:Self)->Self;} pub struct Value{n:u64} impl Pick for Value{#[total] fn pick(self:Value)->Value{return self;}}";
    let source = r#"
        mod a; mod b;
        use crate::a::Pick as P; use crate::a::Pick as Q;
        use crate::a::Value as A; use crate::b::Pick as R; use crate::b::Value as B;
        #[total] fn first<T:P>(x:T)->T { return <T as Q>::pick(x); }
        #[total] fn forward<U:Q>(x:U)->U { return first::<U>(x); }
        #[total] fn other<V:R>(x:V)->V { return <V as R>::pick(x); }
        fn main()->u64 {
            let a:A=new A{n:2};let b:B=new B{n:3};
            let c:A=forward::<A>(a);let d:B=other::<B>(b);
            return c.n+d.n;
        }
    "#;
    let parts = [("", source, 0), ("a", child, 1000), ("b", child, 2000)];
    let p = compile(&parts).unwrap();
    assert_eq!(p, compile(&[parts[2], parts[0], parts[1]]).unwrap());
    let wrong = source.replace("forward::<A>(a)", "forward::<B>(b)");
    let err = compile(&[("", &wrong, 0), parts[1], parts[2]]).unwrap_err();
    assert!(
        err[0]
            .message
            .contains("does not implement required trait bound")
    );
    let wrong = source.replace("fn forward<U:Q>", "fn forward<U:R>");
    let err = compile(&[("", &wrong, 0), parts[1], parts[2]]).unwrap_err();
    assert!(err[0].message.contains("same declared trait bound"));
    let shadow = source
        .replace("fn first<T:P>", "fn first<P:P>")
        .replace("(x:T)->T { return <T as Q>", "(x:P)->P { return <P as Q>");
    let err = compile(&[("", &shadow, 0), parts[1], parts[2]]).unwrap_err();
    assert!(
        err[0]
            .message
            .contains("generic parameter cannot name a trait bound")
    );
}

#[test]
fn multiple_distinct_binders_and_structural_only_validation_are_exact() {
    let src = format!(
        "{T} {I} #[total] fn both<X:T,Y:T>(x:X,y:Y)->u64{{return <X as T>::f(x)+<Y as T>::f(y);}}"
    );
    compile(&[(
        "",
        &format!("{src} fn main()->u64{{return both::<u64,u64>(1,2);}}"),
        0,
    )])
    .unwrap();
    rejects(
        &format!("{src} fn main()->u64{{return both::<u64,u8>(1,2);}}"),
        "does not implement required trait bound",
    );
    let structurally_valid =
        format!("{T} {I} #[total] fn bad<X:T>(x:X)->u64{{return <X as T>::f(true);}}");
    compile(&[("", &structurally_valid, 0)]).unwrap();
    rejects(
        &format!("{structurally_valid} fn main()->u64{{return bad::<u64>(1);}}"),
        "expected U64",
    );
}

#[test]
fn stale_bound_metadata_cannot_silently_select_other_function() {
    let source = format!("{T} {I} {WRAP} fn main()->u64{{return wrap::<u64>(42);}}");
    let raw = RawModuleUnit {
        path: vec![],
        file: parse_project_module(&source).unwrap(),
        offset: 0,
    };
    let p = resolve_project_modules(vec![raw]).unwrap();
    let mut missing = p.clone();
    missing.functions.retain(|f| f.name != "wrap");
    assert!(
        lower(&missing).unwrap_err()[0]
            .message
            .contains("unknown bounded generic template")
    );
    let mut invalid = p;
    let f = invalid
        .functions
        .iter_mut()
        .find(|f| f.name.contains("__rable_trait_method_"))
        .unwrap();
    f.params[0].mutable = true;
    assert!(
        lower(&invalid).unwrap_err()[0]
            .message
            .contains("stale concrete trait implementation signature")
    );
}

const METHOD: &str = "struct Box<T>{value:T} impl<X:T> Box<X>{#[total] fn score(self:Box<X>)->u64{return <X as T>::f(self.value);}}";

#[test]
fn unused_bounded_methods_validate_symbolically_without_a_dummy_impl() {
    let source = format!("{T} {A} {METHOD} fn main()->u64{{return 0;}}");
    let p = compile(&[("", &source, 0)]).unwrap();
    assert_eq!(p.functions.len(), 1);
    for (before, after, reason) in [
        (
            "::f(self.value)",
            "::absent(self.value)",
            "unknown trait member",
        ),
        ("::f(self.value)", "::f()", "expects 1 arguments"),
        ("<X as T>", "<X as A>", "exact declared trait bound"),
        ("X:T>", "X:Missing>", "unknown symbol"),
    ] {
        rejects(&source.replace(before, after), reason);
    }
    let missing = source.replace(
        "return 0;",
        "let b:Box<u64>=new Box<u64>{value:4};return b.score();",
    );
    rejects(&missing, "does not implement required trait bound");
    // Monomorphizing the record must not require every method on it to exist.
    compile(&[("", &missing.replace("b.score()", "b.value"), 0)]).unwrap();
}

#[test]
fn bounded_methods_require_membership_even_when_the_body_does_not_dispatch() {
    let source = format!(
        "{T} {I} struct Marker<X>{{n:u64}} impl<X:T> Marker<X>{{#[total] fn n(self:Marker<X>)->u64{{return self.n;}}}} fn main()->u64{{let b:Marker<u64>=new Marker<u64>{{n:7}};return b.n();}}"
    );
    compile(&[("", &source, 0)]).unwrap();
    rejects(
        &source.replace("Marker<u64>", "Marker<bool>"),
        "does not implement required trait bound",
    );
}

#[test]
fn forwarding_between_methods_checks_the_symbolic_bound_not_the_binder_name() {
    let source = format!(
        "{T} {I} {A} {METHOD} impl<Y:T> Box<Y>{{#[total] fn score_again(self:Box<Y>)->u64{{return self.score();}}}} fn main()->u64{{return 0;}}"
    );
    compile(&[("", &source, 0)]).unwrap();
    for new_header in ["impl<Y:A>", "impl<Y>"] {
        rejects(
            &source.replace("impl<Y:T>", new_header),
            "same declared trait bound",
        );
    }
}

#[test]
fn bounded_method_uses_defining_modules_trait_identity_not_the_callers_alias() {
    // Both interfaces and methods have identical source names and signatures.
    let a = "pub trait Item{fn f(self:Self)->u64;} impl Item for u64{#[total] fn f(self:u64)->u64{return self;}}";
    let b = "pub trait Item{fn f(self:Self)->u64;} impl Item for bool{#[total] fn f(self:bool)->u64{return 0;}}";
    let c = "use crate::a::Item as Bound; pub struct C<X>{n:X} impl<X:Bound> C<X>{#[total] pub fn get(self:C<X>)->u64{return <X as Bound>::f(self.n);}}";
    let root = "mod a;mod b;mod c;use crate::b::Item as Bound;use crate::c::C as C; fn main()->u64{let x:C<u64>=new C<u64>{n:7};return x.get();}";
    let parts = [("", root, 0), ("a", a, 500), ("b", b, 1000), ("c", c, 1500)];
    let p = compile(&parts).unwrap();
    assert_eq!(
        p,
        compile(&[parts[3], parts[1], parts[0], parts[2]]).unwrap()
    );
    let wrong = root.replace("C<u64>", "C<bool>").replace("n:7", "n:true");
    let err = compile(&[("", &wrong, 0), parts[1], parts[2], parts[3]]).unwrap_err();
    assert!(
        err[0]
            .message
            .contains("does not implement required trait bound"),
        "{err:?}"
    );
}

#[test]
fn bounded_method_receiver_cannot_silently_change_after_elaboration() {
    let source = format!("{T} {METHOD} fn main()->u64{{return 0;}}");
    let file = parse_project_module(&source).unwrap();
    let mut p = resolve_project_modules(vec![RawModuleUnit {
        path: vec![],
        offset: 0,
        file,
    }])
    .unwrap();
    let method = p
        .functions
        .iter_mut()
        .find(|f| f.name.contains("__rable_value_method_"))
        .unwrap();
    method.params[0].ty = rable_syntax::Type::Bool;
    let err = lower(&p).unwrap_err();
    assert!(
        err[0]
            .message
            .contains("inconsistent bounded method receiver")
    );
}

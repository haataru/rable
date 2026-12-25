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

const TRAIT: &str = "pub trait Magnitude{fn magnitude(self:Self)->u64;} pub struct Distance{value:u64} impl Magnitude for Distance{#[total] fn magnitude(self:Distance)->u64{return self.value;}}";

#[test]
fn explicit_interface_call_matches_concrete_free_function_mir() {
    let a = format!(
        "{TRAIT} fn main()->u64{{let d:Distance=new Distance{{value:42}};return <Distance as Magnitude>::magnitude(d);}}"
    );
    let mut p = compile(&[("", &a, 0)]).unwrap();
    let synthetic = p
        .functions
        .iter()
        .find(|f| f.name != "main")
        .unwrap()
        .name
        .clone();
    let free = format!(
        "struct Distance{{value:u64}} #[total] fn {synthetic}(self:Distance)->u64{{return self.value;}} fn main()->u64{{let d:Distance=new Distance{{value:42}};return {synthetic}(d);}}"
    );
    let mut q = compile(&[("", &free, 0)]).unwrap();
    for p in [&mut p, &mut q] {
        p.functions.sort_by(|a, b| a.name.cmp(&b.name));
        for f in &mut p.functions {
            for b in &mut f.blocks {
                for s in &mut b.statements {
                    if let Statement::Check { span, .. } = s {
                        *span = Default::default();
                    }
                }
            }
        }
    }
    assert_eq!(p, q);
}

#[test]
fn aliases_and_sibling_modules_keep_exact_interface_and_record_identity() {
    let root = r#"
        mod a; mod b;
        use crate::a::Magnitude as M1; use crate::a::Magnitude as Alias;
        use crate::a::Distance as A; use crate::a::Distance as Other;
        use crate::b::Magnitude as M2; use crate::b::Distance as B;
        fn main()->u64{
            let a:A=new A{value:2};let b:B=new B{value:3};
            return <A as M1>::magnitude(a)+<Other as Alias>::magnitude(a)+<B as M2>::magnitude(b);
        }
    "#;
    let parts = [("", root, 0), ("a", TRAIT, 1000), ("b", TRAIT, 2000)];
    let p = compile(&parts).unwrap();
    assert_eq!(p, compile(&[parts[2], parts[0], parts[1]]).unwrap());
    let calls = p
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap()
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Call { function, .. } = s {
                Some(function)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 3);
    assert_eq!(calls[0], calls[1]);
    assert_ne!(calls[0], calls[2]);

    let wrong = root.replace("<B as M2>::magnitude(b)", "<A as M1>::magnitude(b)");
    assert!(compile(&[("", &wrong, 0), parts[1], parts[2]]).is_err());
    let foreign = "mod a; use crate::a::Magnitude as T; impl T for u64 {#[total] fn magnitude(self:u64)->u64{return self;}}";
    let err = compile(&[("", foreign, 0), parts[1]]).unwrap_err();
    assert!(err[0].message.contains("trait declared in this module"));
    let hidden = TRAIT.replace("pub trait", "trait");
    let err = compile(&[("", root, 0), ("a", &hidden, 1000), parts[2]]).unwrap_err();
    assert!(err[0].message.contains("private"));
}

#[test]
fn rejects_malformed_unused_interface_and_concrete_impls() {
    let interface = "trait T{fn f(self:Self)->u64;}";
    for (s, m) in [
        ("trait T{}", "at least one"),
        ("trait T{fn f(x:Self)->u64;}", "self:Self"),
        ("trait T{fn f(self:u64)->u64;}", "self:Self"),
        ("trait T{fn f(self:Self,x:&u64)->u64;}", "scalar or Self"),
        (
            "trait T{fn f(self:Self)->u64 ensures{result==0};}",
            "abstract contracts",
        ),
        (
            "trait T{fn f(self:Self)->u64;fn f(self:Self)->u64;}",
            "duplicate trait signature",
        ),
    ] {
        rejects(s, m);
    }
    for (body, m) in [
        ("", "missing trait implementation"),
        ("#[total] fn g(self:u64)->u64{return 0;}", "extra trait"),
        (
            "#[total] fn f(self:u64)->u64{return 0;} #[total] fn f(self:u64)->u64{return 0;}",
            "duplicate trait implementation method",
        ),
        ("fn f(self:u64)->u64{return 0;}", "effect-free"),
        (
            "#[total] fn f(self:u8)->u64{return 0;}",
            "signature mismatch",
        ),
        (
            "#[total] fn f(mut self:u64)->u64{return 0;}",
            "signature mismatch",
        ),
        (
            "#[total] fn f(self:u64,x:u64)->u64{return x;}",
            "signature mismatch",
        ),
        (
            "#[total] fn f(self:u64)->u8{return 0;}",
            "signature mismatch",
        ),
        (
            "#[total] fn f(self:u64)->u64{return undeclared;}",
            "unknown",
        ),
    ] {
        rejects(&format!("{interface} impl T for u64{{{body}}}"), m);
    }
    let valid =
        format!("{interface} impl T for u64{{#[total] fn f(self:u64)->u64{{return self;}}}}");
    rejects(
        &format!("{valid} impl T for u64{{#[total] fn f(self:u64)->u64{{return self;}}}}"),
        "duplicate trait implementation",
    );
    rejects(
        &format!("{valid} fn f()->u64{{return <u8 as T>::f(1);}}"),
        "no matching concrete trait method",
    );
    rejects(
        &format!("{valid} fn f()->u64 ensures{{result==<u64 as T>::f(1)}}{{return 0;}}"),
        "runtime code",
    );
    rejects(
        &format!("{valid} fn f<A>() -> u64{{return <u64 as T>::f(1);}}"),
        "nongeneric",
    );
    rejects(
        &format!("{valid} fn f()->u64{{return <u64 as T>::f();}}"),
        "expects 1 arguments",
    );
    rejects(
        &format!("{valid} fn f()->u64{{return <u64 as T>::f(true);}}"),
        "expected U64",
    );
    rejects(
        &format!("{interface} impl T for &u64{{#[total] fn f(self:&u64)->u64{{return 0;}}}}"),
        "nongeneric record",
    );
    rejects(
        &format!(
            "{interface} struct Box<A>{{n:A}} impl T for Box<u64>{{#[total] fn f(self:Box<u64>)->u64{{return self.n;}}}}"
        ),
        "nongeneric record",
    );
    for src in [
        interface,
        valid.as_str(),
        "fn f()->u64{return <u64 as T>::f(1);}",
    ] {
        assert!(
            rable_syntax::parse(src).unwrap_err()[0]
                .message
                .contains("ordinary project resolution")
        );
        assert!(rable_syntax::parse_module(src).is_err());
    }
}

#[test]
fn two_interfaces_for_same_concrete_type_and_inherent_method_are_distinct() {
    let source = r#"
        trait A{fn value(self:Self)->u64;}
        trait B{fn value(self:Self)->u64;}
        struct Point{x:u64}
        impl Point{#[total] fn value(self:Point)->u64{return self.x;}}
        impl A for Point{#[total] fn value(self:Point)->u64{return self.value();}}
        impl B for Point{#[total] fn value(self:Point)->u64{return <Point as A>::value(self);}}
        fn main()->u64{let p:Point=new Point{x:1};return p.value()+<Point as A>::value(p)+<Point as B>::value(p);}
    "#;
    let p = compile(&[("", source, 0)]).unwrap();
    let calls = p
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap()
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Call { function, .. } = s {
                Some(function)
            } else {
                None
            }
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(calls.len(), 3);
    let cyclic = source.replace("return self.value();", "return <Point as B>::value(self);");
    rejects(&cyclic, "recursive");
}

#[test]
fn trait_owner_may_implement_imported_public_record_without_changing_inherent_namespace() {
    let t = "use crate::data::Point as P; pub trait T{fn read(self:Self)->u64;} impl T for P{#[total] fn read(self:P)->u64{return self.x;}}";
    let p = "pub struct Point{x:u64}";
    let root = "mod data; mod traits; use crate::traits::T; use crate::data::Point; fn main()->u64{let p:Point=new Point{x:42};return <Point as T>::read(p);}";
    compile(&[("", root, 0), ("data", p, 500), ("traits", t, 1000)]).unwrap();
    let duplicate = format!(
        "{t} use crate::data::Point as Again; impl T for Again{{#[total] fn read(self:Again)->u64{{return self.x;}}}}"
    );
    let err = compile(&[
        ("", root, 0),
        ("data", p, 500),
        ("traits", &duplicate, 1000),
    ])
    .unwrap_err();
    assert!(err[0].message.contains("duplicate trait implementation"));
}

#[test]
fn generated_target_is_not_a_source_function() {
    let src = format!(
        "{TRAIT} fn main()->u64{{let d:Distance=new Distance{{value:42}};return <Distance as Magnitude>::magnitude(d);}}"
    );
    let p = compile(&[("", &src, 0)]).unwrap();
    let symbol = &p.functions.iter().find(|f| f.name != "main").unwrap().name;
    rejects(
        &format!(
            "{TRAIT} fn main()->u64{{let d:Distance=new Distance{{value:42}};return {symbol}(d);}}"
        ),
        "unknown symbol",
    );
    rejects(&format!("{TRAIT} fn {symbol}(){{}}"), "collides");
}

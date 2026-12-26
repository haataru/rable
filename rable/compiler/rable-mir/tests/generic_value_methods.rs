use rable_mir::{Program, RawModuleUnit, Statement, lower, resolve_project_modules};
use rable_syntax::{Diagnostic, parse_project_module};

fn compile(parts: &[(&str, &str, usize)]) -> Result<Program, Vec<Diagnostic>> {
    let mut units = vec![];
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

fn calls(p: &Program) -> Vec<&str> {
    p.functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap()
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| match s {
            Statement::Call { function, .. } => Some(function.as_str()),
            _ => None,
        })
        .collect()
}

const BOX: &str = "pub struct Box<T>{value:T} impl<U> Box<U>{#[total] pub fn get(self:Box<U>)->U{return self.value;}}";
const TAG: &str = "pub const WIDTH:u64=4; pub struct Tag<T,const N:u64>{flag:bool} impl<A,const B:u64> Tag<A,const B>{#[total] pub fn width(self:Tag<A,const B>)->u64{return B;}}";

#[test]
fn one_instance_per_canonical_module_type_and_capacity_not_per_import_or_layout() {
    let source = r#"
        mod a; mod b;
        use crate::a::Tag as Left; use crate::a::Tag as Alias;
        use crate::a::WIDTH as CAP; use crate::b::Tag as Right;
        fn main()->u64{
            let l:Left<bool,const 4>=new Left<bool,const 4>{flag:true};
            let alias:Alias<bool,const CAP>=new Alias<bool,const CAP>{flag:false};
            let type_change:Left<u64,const 4>=new Left<u64,const 4>{flag:true};
            let cap_change:Left<bool,const 0>=new Left<bool,const 0>{flag:true};
            let other:Right<bool,const 4>=new Right<bool,const 4>{flag:true};
            return l.width()+alias.width()+type_change.width()+cap_change.width()+other.width();
        }
    "#;
    let parts = [("", source, 0), ("a", TAG, 1000), ("b", TAG, 2000)];
    let p = compile(&parts).unwrap();
    let reversed = [parts[2], parts[1], parts[0]];
    assert_eq!(p, compile(&reversed).unwrap());
    let calls = calls(&p);
    assert_eq!(calls.len(), 5);
    assert_eq!(calls[0], calls[1]);
    let unique: std::collections::BTreeSet<_> = calls.into_iter().collect();
    assert_eq!(unique.len(), 4);
}

#[test]
fn method_is_an_ordinary_explicit_specialization_not_a_new_mir_operation() {
    let src = "struct Box<T>{value:T} impl<U> Box<U>{#[total] fn get(self:Box<U>)->U ensures{result==old(self).value}{return self.value;}} fn main()->u16{let b:Box<u16>=new Box<u16>{value:42};return b.get();}";
    let free = "struct Box<T>{value:T} #[total] fn __rable_value_method_3_Box_3_get<U>(self:Box<U>)->U ensures{result==old(self).value}{return self.value;} fn main()->u16{let b:Box<u16>=new Box<u16>{value:42};return __rable_value_method_3_Box_3_get::<u16>(b);}";
    assert_same_mir(src, free);
}

/// Ignore diagnostic locations, which shift when spelling changes.
fn assert_same_mir(src: &str, free: &str) {
    let mut method = compile(&[("", src, 0)]).unwrap();
    let mut ordinary = compile(&[("", free, 0)]).unwrap();
    for p in [&mut method, &mut ordinary] {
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
    assert_eq!(method, ordinary);
}

#[test]
fn const_only_template_method_accepts_exact_bounds() {
    let p=compile(&[("", "struct Size<const N:u64>{tag:bool} impl<const M:u64> Size<const M>{#[total] fn get(self:Size<const M>)->u64{return M;}} fn main()->u64{let s:Size<const 32>=new Size<const 32>{tag:true};return s.get();}",0)]).unwrap();
    assert_eq!(calls(&p).len(), 1);
}

fn rejects(src: &str, expected: &str) {
    let err = compile(&[("", src, 0)]).unwrap_err();
    assert!(
        err.iter().any(|e| e.message.contains(expected)),
        "expected {expected}: {err:?}"
    );
}

#[test]
fn invalid_impl_headers_and_unused_declarations_are_not_lost() {
    let record = "struct Box<T>{value:T}";
    for (header, expected) in [
        ("impl<T> Box<u8>", "repeat all"),
        ("impl<T> Box", "repeat all"),
        ("impl Box<u8>", "repeat all"),
        ("impl<const N:u64,T> Box<T,const N>", "must precede"),
        ("impl<Box> Box<Box>", "shadow"),
        ("impl<T,T> Box<T,T>", "duplicate"),
        ("impl<T,U> Box<U,T>", "repeat all"),
        ("impl<T,U> Box<T,U>", "arity/kinds"),
        ("impl<A,B,C,D,E> Box<A,B,C,D,E>", "at most four"),
    ] {
        rejects(
            &format!("{record} {header}{{#[total] fn get(self:Box<T>)->u64{{return 0;}}}}"),
            expected,
        );
    }
    for (method, err) in [
        ("fn f<const C:u64>(self:Box<T>){}", "method-local const"),
        ("fn f(mut self:Box<T>){}", "first parameter"),
        ("fn f(self:Box<u8>){}", "first parameter"),
        ("fn f(self:Box<T>,x:&T){}", "copy values"),
        ("fn f(self:Box<T>){let x=not_declared();}", "not_declared"),
    ] {
        rejects(
            &format!("{record} impl<T> Box<T>{{#[total] {method}}}"),
            err,
        );
    }
    rejects(
        &format!("{BOX} impl<X> Box<X>{{#[total] fn get(self:Box<X>)->X{{return self.value;}}}}"),
        "duplicate method",
    );
    rejects(
        &format!("{BOX} fn f<T>(x:T)->T{{return x.get();}}"),
        "not a type parameter",
    );
    rejects(
        &format!("{BOX} fn f(x:Box<u16>)->u16 ensures{{result==x.get()}}{{return 0;}}"),
        "pure specifications",
    );
    rejects(
        &format!(
            "{BOX} fn main()->u16{{let x:Box<[u8;2]>=new Box<[u8;2]>{{value:[0,1]}};return x.get();}}"
        ),
        "explicit scalar and const arguments",
    );
    rejects(
        &format!("{BOX} fn main()->u16{{let x:Box=new Box<u16>{{value:0}};return x.get();}}"),
        "explicit scalar and const arguments",
    );
    rejects(
        &format!(
            "{TAG} fn main()->u64{{let n:u64=2;let x:Tag<u8,const n>=new Tag<u8,const n>{{flag:true}};return x.width();}}"
        ),
        "'n'",
    );
    rejects(
        &format!(
            "{TAG} fn main()->u64{{let x:Tag<u8,const 33>=new Tag<u8,const 33>{{flag:true}};return x.width();}}"
        ),
        "32",
    );
    let err = rable_syntax::parse(
        "struct Box<T>{n:T} impl<T> Box<T>{#[total] fn get(self:Box<T>)->T{return self.n;}}",
    )
    .unwrap_err();
    assert!(err[0].message.contains("ordinary project resolution"));
}

#[test]
fn parametric_wrapper_and_method_forwarding_match_explicit_calls() {
    let source = r#"
        struct Box<T,const N:u64>{data:[T;N]}
        impl<U,const M:u64> Box<U,const M>{
            #[total] fn at(self:Box<U,const M>,i:u64)->U
                requires{i<M} ensures{result==old(self).data[i]}{return self.data[i];}
            #[total] fn first(self:Box<U,const M>)->U
                requires{M>0} ensures{result==old(self).data[0]}{return self.at(0);}
        }
        #[total] fn get<V,const C:u64>(x:Box<V,const C>,i:u64)->V
            requires{i<C} ensures{result==old(x).data[i]}{return x.at(i);}
        fn main()->u16{
            let x:Box<u16,const 2>=new Box<u16,const 2>{data:[42,128]};
            return x.first()+get::<u16,const 2>(x,1);
        }
    "#;
    let ordinary = source
        .replace("impl<U,const M:u64> Box<U,const M>{", "")
        .replace(
            "fn at(",
            "fn __rable_value_method_3_Box_2_at<U,const M:u64>(",
        )
        .replace(
            "fn first(",
            "fn __rable_value_method_3_Box_5_first<U,const M:u64>(",
        )
        .replace(
            "return self.at(0);",
            "return __rable_value_method_3_Box_2_at::<U,const M>(self,0);",
        )
        .replace("}\n        #[total] fn get", "\n        #[total] fn get")
        .replace(
            "return x.at(i);",
            "return __rable_value_method_3_Box_2_at::<V,const C>(x,i);",
        )
        .replace(
            "x.first()",
            "__rable_value_method_3_Box_5_first::<u16,const 2>(x)",
        );
    let mut method = compile(&[("", source, 0)]).unwrap();
    let mut baseline = compile(&[("", &ordinary, 0)]).unwrap();
    for p in [&mut method, &mut baseline] {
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
    assert_eq!(method, baseline);
}

#[test]
fn forwarded_receiver_argument_domain_is_checked_after_concrete_substitution() {
    let base = "struct Phantom<T>{n:u8} impl<T> Phantom<T>{#[total] fn value(self:Phantom<T>)->u8{return self.n;}} #[total] fn read<U>(x:Phantom<U>)->u8{return x.value();}";
    for t in ["[u8;2]", "Marker"] {
        let main = format!(
            "{base} struct Marker{{a:u8}} fn main()->u8{{let x:Phantom<{t}>=new Phantom<{t}>{{n:42}};return read::<{t}>(x);}}"
        );
        rejects(
            &main,
            "generic method specialization requires scalar type arguments",
        );
    }
    compile(&[("",&format!("{base} fn main()->u8{{let x:Phantom<bool>=new Phantom<bool>{{n:42}};return read::<bool>(x);}}"),0)]).unwrap();

    // Direct ordinary free functions must retain the existing owned-argument
    // profile even if their source name resembles a generated method symbol.
    compile(&[("", "struct Phantom<T>{n:u8} #[total] fn __rable_value_method_7_Phantom_5_value<T>(x:Phantom<T>)->u8{return x.n;} fn main()->u8{let x:Phantom<[u8;2]>=new Phantom<[u8;2]>{n:42};return __rable_value_method_7_Phantom_5_value::<[u8;2]>(x);}",0)]).unwrap();
}

#[test]
fn unused_generic_calls_still_resolve_lexically_and_reject_invalid_contracts() {
    for (suffix, reason) in [
        (
            "fn f<T>(x:Box<T>)->T{return x.missing();}",
            "unknown method",
        ),
        (
            "fn f<T>(x:Box<T>)->T{return x.get(0);}",
            "expects 1 arguments",
        ),
        ("fn f<T>(x:T)->T{return x.get();}", "not a type parameter"),
        (
            "fn f<T>(x:Box<T>)->T requires{x.get()==0}{return x.value;}",
            "pure specifications",
        ),
        (
            "fn f<T>(x:Box<T>)->T{let x=0;return x.get();}",
            "explicit record or enum type",
        ),
        (
            "fn f<T>(x:Box<T>,n:&u8)->T{return x.get();}",
            "effect-free copy-value",
        ),
    ] {
        rejects(&format!("{BOX} {suffix}"), reason);
    }
    let source = "struct Box<T>{n:T} impl<U> Box<U>{#[total] fn cycle(self:Box<U>)->U{return self.cycle();}} fn main()->u8{let x:Box<u8>=new Box<u8>{n:1};return x.cycle();}";
    rejects(source, "recursive");

    // The local parser is used by specialized source paths. It must not
    // acquire generic invocation semantics as a side effect of project work.
    let local = "struct Box{n:u8} impl Box{#[total] fn get(self:Box)->u8{return self.n;}} fn f<T>(x:Box)->u8{return x.get();}";
    assert!(
        rable_syntax::parse(local).unwrap_err()[0]
            .message
            .contains("copy-value function")
    );
}

#[test]
fn parametric_calls_select_canonical_method_template_across_modules() {
    let source = r#"
        mod a; mod b;
        use crate::a::Tag as Left; use crate::a::Tag as Alias;
        use crate::a::WIDTH as CAP; use crate::b::Tag as Right;
        #[total] fn l<T,const C:u64>(x:Left<T,const C>)->u64{return x.width();}
        #[total] fn alias_read<U,const D:u64>(x:Alias<U,const D>)->u64{return x.width();}
        #[total] fn r<V,const E:u64>(x:Right<V,const E>)->u64{return x.width();}
        fn main()->u64{
            let l0:Left<bool,const 4>=new Left<bool,const 4>{flag:true};
            let a0:Alias<bool,const CAP>=new Alias<bool,const CAP>{flag:false};
            let r0:Right<bool,const 4>=new Right<bool,const 4>{flag:true};
            let l1:Left<u8,const 0>=new Left<u8,const 0>{flag:true};
            return l::<bool,const 4>(l0)+alias_read::<bool,const CAP>(a0)+r::<bool,const 4>(r0)+l::<u8,const 0>(l1);
        }
    "#;
    let parts = [("", source, 0), ("a", TAG, 1000), ("b", TAG, 2000)];
    let p = compile(&parts).unwrap();
    let mut keys = std::collections::BTreeSet::new();
    for f in &p.functions {
        for statement in f.blocks.iter().flat_map(|b| &b.statements) {
            if let Statement::Call { function, .. } = statement
                && function.contains("__rable_value_method_")
            {
                keys.insert(function);
            }
        }
    }
    assert_eq!(keys.len(), 3);
    assert_eq!(p, compile(&[parts[2], parts[0], parts[1]]).unwrap());
}

#[test]
fn stale_scalar_only_template_metadata_is_rejected() {
    for name in ["missing", "ordinary"] {
        let mut p = rable_syntax::parse("fn ordinary()->u8{return 0;}").unwrap();
        p.scalar_only_generic_functions.insert(name.into());
        assert!(
            lower(&p).unwrap_err()[0]
                .message
                .contains("must name a generic function template")
        );
    }
}

const PAIR: &str = "pub struct Pair<T,const N:u64>{value:T} impl<X,const M:u64> Pair<X,const M>{#[total] pub fn select<Y>(self:Pair<X,const M>,fallback:Y)->Y ensures{result==old(fallback)}{return fallback;} #[total] pub fn cap<Y>(self:Pair<X,const M>,fallback:Y)->u64{return M;} }";

#[test]
fn method_local_types_and_owner_const_arguments_keep_distinct_positions() {
    let source = format!(
        "{PAIR} fn main()->u64{{let p:Pair<u8,const 5>=new Pair<u8,const 5>{{value:1}}; let x:u64=p.select::<u64>(7); if p.select::<bool>(true){{return p.cap::<u64>(1)+x;}}return 0;}}"
    );
    let p = compile(&[("", &source, 0)]).unwrap();
    let names = calls(&p);
    assert_eq!(names.len(), 3);
    assert_ne!(names[0], names[1]);
    let free = "pub struct Pair<T,const N:u64>{value:T} #[total] fn __rable_value_method_4_Pair_6_select<X,Y,const M:u64>(self:Pair<X,const M>,fallback:Y)->Y ensures{result==old(fallback)}{return fallback;} #[total] fn __rable_value_method_4_Pair_3_cap<X,Y,const M:u64>(self:Pair<X,const M>,fallback:Y)->u64{return M;} fn main()->u64{let p:Pair<u8,const 5>=new Pair<u8,const 5>{value:1};let x:u64=__rable_value_method_4_Pair_6_select::<u8,u64,const 5>(p,7);if __rable_value_method_4_Pair_6_select::<u8,bool,const 5>(p,true){return __rable_value_method_4_Pair_3_cap::<u8,u64,const 5>(p,1)+x;}return 0;}";
    let mut ordinary = compile(&[("", free, 0)]).unwrap();
    let mut method = p;
    for p in [&mut method, &mut ordinary] {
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
    assert_eq!(method, ordinary);
}

#[test]
fn method_local_types_forward_generics_across_modules_and_non_generic_receivers() {
    let source = "mod a; use crate::a::Pair as P; #[total] fn pass<A,B,const C:u64>(x:P<A,const C>,value:B)->B{return x.select::<B>(value);} struct Tag{n:u64} impl Tag{#[total] fn id<U>(self:Tag,n:U)->U{return n;}} fn main()->u64{let p:P<u8,const 4>=new P<u8,const 4>{value:1};let t:Tag=new Tag{n:0};return t.id::<u64>(pass::<u8,u64,const 4>(p,42));}";
    let parts = [("", source, 0), ("a", PAIR, 1000)];
    let p = compile(&parts).unwrap();
    assert_eq!(p, compile(&[parts[1], parts[0]]).unwrap());
    assert_eq!(calls(&p).len(), 2);
}

#[test]
fn method_local_type_argument_errors_are_not_inferred_or_ignored() {
    for (call, reason) in [
        ("p.select(7)", "expects 1 explicit method type arguments"),
        (
            "p.select::<u64,bool>(7)",
            "expects 1 explicit method type arguments",
        ),
        ("p.select::<const 4>(7)", "require scalar types"),
        ("p.select::<[u64;1]>(7)", "require scalar types"),
        ("p.select::<u64>(true)", "expected U64"),
    ] {
        rejects(
            &format!(
                "{PAIR} fn main()->u64{{let p:Pair<u8,const 5>=new Pair<u8,const 5>{{value:1}};return {call};}}"
            ),
            reason,
        );
    }
    for (declaration, reason) in [
        (
            "fn select<X>(self:Pair<X,const M>,x:X)->X",
            "must not shadow",
        ),
        (
            "fn select<M>(self:Pair<X,const M>,x:M)->M",
            "must not shadow",
        ),
        (
            "fn select<Pair>(self:Pair<X,const M>,x:Pair)->Pair",
            "must not shadow",
        ),
        (
            "fn select<const C:u64>(self:Pair<X,const M>,x:u64)->u64",
            "method-local const",
        ),
        (
            "fn select<A,B,C>(self:Pair<X,const M>,x:A)->A",
            "combined generic parameters",
        ),
    ] {
        rejects(
            &format!(
                "struct Pair<T,const N:u64>{{value:T}} impl<X,const M:u64> Pair<X,const M>{{#[total] {declaration}{{return x;}}}}"
            ),
            reason,
        );
    }
    rejects(
        "trait T{fn f(self:Self)->u64;} struct Box<X>{x:X} impl<X:T> Box<X>{#[total] fn m<Y>(self:Box<X>,y:Y)->Y{return y;}}",
        "method-local types with bounded impls",
    );
    rejects(
        "trait T{fn f(self:Self)->u64;} struct Box{x:u64} impl Box{#[total] fn m<Y:T>(self:Box,y:Y)->Y{return y;}}",
        "declare inherent method bounds",
    );
    rejects(
        "struct Box<T>{x:T} impl<X> Box<X>{#[total] fn m<Y>(self:Box<Y>,y:Y)->Y{return y;}}",
        "exact impl receiver",
    );
    assert!(
        rable_syntax::parse(
            "struct Box{x:u64} impl Box{#[total] fn m<Y>(self:Box,y:Y)->Y{return y;}}"
        )
        .is_err()
    );
}

#[test]
fn unused_method_local_parameters_still_require_valid_resolution() {
    compile(&[(
        "",
        "struct Box<T>{value:T} impl<T> Box<T>{#[total] fn f<V>(self:Box<T>){} }",
        0,
    )])
    .unwrap();
    rejects(
        &format!(
            "{PAIR} #[total] fn unused<T,const N:u64>(p:Pair<T,const N>)->u64{{return p.select::<Missing>(1);}}"
        ),
        "unknown symbol",
    );
    rejects(
        &format!(
            "{PAIR} #[total] fn unused<T,const N:u64>(p:Pair<T,const N>)->T{{return p.select(1);}}"
        ),
        "explicit method type arguments",
    );
    rejects(
        &format!(
            "{PAIR} #[total] fn unused<T,const N:u64>(p:Pair<T,const N>)->u64 requires{{p.cap::<bool>(true)==0}}{{return 0;}}"
        ),
        "pure specifications",
    );
}

#[test]
fn caller_cannot_select_private_method_or_shadow_nominal_identity() {
    let source = "mod a;mod b;use crate::a::Pair as A;use crate::b::Pair as B; fn main()->u64{let a:A<u8,const 1>=new A<u8,const 1>{value:1};let b:B<u8,const 1>=new B<u8,const 1>{value:2};return a.select::<u64>(3)+b.select::<u64>(4);}";
    let parts = [("", source, 0), ("a", PAIR, 1000), ("b", PAIR, 2000)];
    let p = compile(&parts).unwrap();
    let names = calls(&p);
    assert_eq!(names.len(), 2);
    assert_ne!(names[0], names[1]);
    let hidden = PAIR.replace("pub fn select", "fn select");
    let err = compile(&[parts[0], parts[1], ("b", &hidden, 2000)]).unwrap_err();
    assert!(err[0].message.contains("private"));
}

#[test]
fn enum_method_is_an_ordinary_copy_sum_call_in_mir() {
    // Includes both copying the receiver and returning it through the sum ABI.
    let decl = "enum Flag<T>{On(T),Off}";
    let main = "fn main()->bool{let v:Flag<bool>=Flag::<bool>::On(true);let w:Flag<bool>=CALL;return is_variant(w,Flag::<bool>::On);}";
    let body = "{return self;}";
    let a = format!(
        "{decl} impl<T> Flag<T>{{#[total] fn copy(self:Flag<T>)->Flag<T>{body}}} {}",
        main.replace("CALL", "v.copy()")
    );
    let b = format!(
        "{decl} #[total] fn __rable_value_method_4_Flag_4_copy<T>(self:Flag<T>)->Flag<T>{body} {}",
        main.replace("CALL", "__rable_value_method_4_Flag_4_copy::<bool>(v)")
    );
    assert_same_mir(&a, &b);
}

#[test]
fn inherent_enum_methods_keep_module_identity_and_privacy() {
    let source = "mod a; mod b; use crate::a::Flag as A; use crate::a::Flag as Again; use crate::b::Flag as B;
        fn main()->u64{let a:A=A::On;let x:Again=Again::Off;let b:B=B::On;return a.n()+x.n()+b.n();}";
    let a = "pub enum Flag{On,Off} impl Flag{#[total] pub fn n(self:Flag)->u64{return 10;}}";
    let b = a.replace("10", "20");
    let p = compile(&[("", source, 0), ("a", a, 400), ("b", &b, 800)]).unwrap();
    let calls = calls(&p);
    assert_eq!(calls.len(), 3);
    assert_eq!(calls[0], calls[1]);
    assert_ne!(calls[0], calls[2]);
    for (root, child, expected) in [
        (source.to_owned(), a.replace("pub fn", "fn"), "private"),
        (
            format!("{source} impl A{{#[total] fn bad(self:A){{}}}}"),
            a.into(),
            "locally declared",
        ),
    ] {
        let diag = compile(&[("", &root, 0), ("a", &child, 400), ("b", &b, 800)]).unwrap_err();
        assert!(
            diag.iter().any(|e| e.message.contains(expected)),
            "{diag:?}"
        );
    }
}

#[test]
fn enum_method_rejects_malformed_unused_templates_and_out_of_profile_dispatch() {
    let decl = "enum Flag<T>{On(T),Off}";
    for (extra, expected) in [
        ("impl<U> Flag<U>{#[total] fn read(self:Flag<bool>)->bool{return true;}}", "exact impl receiver"),
        ("impl<T,U> Flag<T,U>{#[total] fn read(self:Flag<T,U>)->bool{return true;}}", "arity/kinds"),
        ("impl<T> Flag<T>{#[total] fn f(self:Flag<T>)->T{return missing();}}", "missing"),
        ("impl<T> Flag<T>{#[total] fn f<T>(self:Flag<T>,y:T)->T{return y;}}", "must not shadow"),
        ("impl<T> Flag<T>{#[total] fn f<U>(self:Flag<T>,y:U)->Flag<T,U>{return self;}}", "ordinary copy values"),
        ("impl<T> Flag<T>{#[total] fn f<U>(self:Flag<T>,y:U)->Missing<T,U>{return self;}}", "unknown symbol"),
        ("trait Value{fn value(self:Self)->bool;} impl<T:Value> Flag<T>{#[total] fn f(self:Flag<T>)->bool{return true;}}", "enum methods cannot"),
        ("impl<T> Flag<T>{#[total] fn is_on(self:Flag<T>)->bool{return true;}}
         struct Record{n:u64} fn test(v:Flag<Record>)->bool{return v.is_on();}", "copy-value function"),
        ("trait Value{fn value(self:Self)->bool;} impl Value for u8{#[total] fn value(self:u8)->bool{return true;}}
         fn test(v:Flag<u8>)->bool{return <u8 as Value>::value(0);}", "qualified trait calls require"),
    ] {
        rejects(&format!("{decl} {extra}"),expected);
    }
    // Project module resolution is the only entry point admitting enum methods.
    assert!(
        rable_syntax::parse(
            "enum Flag{On,Off} impl Flag{#[total] fn f(self:Flag)->bool{return true;}}"
        )
        .is_err()
    );
}

#[test]
fn enum_conversion_is_an_ordinary_two_type_specialization() {
    let decl = "enum Flag<T>{On(T),Off} enum Choice<T,E>{Value(T),Error(E)}";
    let signature = "(self:Flag<T>,err:E)->Choice<T,E>";
    let body = "{match self{Flag::<T>::On(x)=>{return Choice::<T,E>::Value(x);},Flag::<T>::Off=>{return Choice::<T,E>::Error(err);},}}";
    let main = "fn main()->bool{let v:Flag<u64>=Flag::<u64>::Off;let r:Choice<u64,bool>=CALL;return payload(r,Choice::<u64,bool>::Error,0);}";
    let a = format!(
        "{decl} impl<T> Flag<T>{{#[total] fn convert<E>{signature}{body}}} {}",
        main.replace("CALL", "v.convert::<bool>(true)")
    );
    let b = format!(
        "{decl} #[total] fn __rable_value_method_4_Flag_7_convert<T,E>{signature}{body} {}",
        main.replace(
            "CALL",
            "__rable_value_method_4_Flag_7_convert::<u64,bool>(v,true)"
        )
    );
    assert_same_mir(&a, &b);
}

#[test]
fn unused_enum_conversion_and_concrete_arguments_stay_in_profile() {
    let decl = "enum Flag<T>{On(T),Off} impl<T> Flag<T>{#[total] fn has<E>(self:Flag<T>)->bool{return is_variant(self,Flag::<T>::On);}}";
    for (call, reason) in [
        ("v.has()", "expects 1 explicit method type arguments"),
        (
            "v.has::<u64,bool>()",
            "expects 1 explicit method type arguments",
        ),
        ("v.has::<[u64;1]>()", "require scalar types"),
    ] {
        rejects(
            &format!("{decl} fn main()->bool{{let v:Flag<u8>=Flag::<u8>::Off;return {call};}}"),
            reason,
        );
    }
    // A phantom local argument still undergoes scalar checking after substitution.
    rejects(
        &format!(
            "{decl} fn wrap<E>(v:Flag<u8>)->bool{{return v.has::<E>();}} fn main()->bool{{let v:Flag<u8>=Flag::<u8>::Off;return wrap::<[u64;1]>(v);}}"
        ),
        "scalar",
    );
    rejects(
        "enum Flag<T>{On(T)} struct Box<T>{n:T} impl<T> Box<T>{#[total] fn f<U>(self:Box<T>,n:U)->Flag<U>{return Flag::<U>::On(n);}}",
        "ordinary copy values",
    );
}

#[test]
fn method_local_scalar_inference_reuses_exact_specialization_keys() {
    let source = format!(
        "{PAIR} fn main()->u64{{
        let p:Pair<u8,const 5>=new Pair<u8,const 5>{{value:1}};
        let fallback:u64=7;
        let x:u64=p.select(fallback);
        if p.select(true) {{return p.cap(cast::<u64>(1))+x;}}return 0;
    }}"
    );
    let explicit = source
        .replace("p.select(fallback)", "p.select::<u64>(fallback)")
        .replace("p.select(true)", "p.select::<bool>(true)")
        .replace("p.cap(cast", "p.cap::<u64>(cast");
    assert_same_mir(&source, &explicit);
    // Public method import aliases retain exact receiver type and const ordering.
    let main="mod a; use crate::a::Pair as P;
        fn main()->u64{let p:P<u8,const 5>=new P<u8,const 5>{value:1}; let e:u64=42; return p.select(e);}";
    let explicit = main.replace("p.select(e)", "p.select::<u64>(e)");
    let a = compile(&[("", main, 0), ("a", PAIR, 1000)]).unwrap();
    let b = compile(&[("", &explicit, 0), ("a", PAIR, 1000)]).unwrap();
    assert_eq!(calls(&a), calls(&b));
}

#[test]
fn method_local_evidence_is_not_receiver_guessing_or_partial_type_inference() {
    let decl = "struct Tag<T>{value:T} impl<T> Tag<T>{
        #[total] fn choose<A,B>(self:Tag<T>,a:A,b:B)->A{return a;}
        #[total] fn same<A>(self:Tag<T>,a:A,b:A)->A{return a;}
        #[total] fn other<A>(self:Tag<T>,v:T)->T{return v;}
        #[total] fn id<A>(self:Tag<T>,a:A)->A{return a;}
    }";
    for (body, reason) in [
        ("let a:u16=42; return t.choose(a,true);", ""),
        ("let v:u16=1;return t.same(v,0);", ""),
        (
            "let a:u16=42;let b:u8=42;return t.same(a,b);",
            "conflicting scalar type evidence",
        ),
        (
            "return t.choose(cast::<u16>(42),7);",
            "cannot infer method-local type argument 2",
        ),
        (
            "return t.other(1);",
            "cannot infer method-local type argument 1",
        ),
        (
            "let a:u16=1;{let a=1;return t.id(a);}",
            "cannot infer method-local type argument 1",
        ),
        (
            "let a:u8=1;let b:u16=1;return t.choose::<u16>(b,a);",
            "expects 2 explicit method type arguments",
        ),
        (
            "return t.id(42);",
            "cannot infer method-local type argument 1",
        ),
        (
            "let a:[u16;1]=[1];return t.id(a);",
            "cannot infer method-local type argument 1",
        ),
    ] {
        let src = format!("{decl} fn main()->u16{{let t:Tag<u8>=new Tag<u8>{{value:1}};{body}}}");
        if reason.is_empty() {
            compile(&[("", &src, 0)]).unwrap();
        } else {
            rejects(&src, reason);
        }
    }
    rejects(
        &format!("{decl} #[total] fn generic<X>(t:Tag<u8>,n:X)->X{{return t.id(n);}}"),
        "expects 1 explicit method type arguments",
    );
}

#[test]
fn inferred_enum_method_local_scalar_keeps_success_and_error_types_separate() {
    let source = "enum Option<T>{None,Some(T)} enum Result<T,E>{Ok(T),Err(E)}
        impl<T> Option<T>{#[total] fn ok_or<E>(self:Option<T>,error:E)->Result<T,E>{
            match self{Option::<T>::None=>{return Result::<T,E>::Err(error);},
                Option::<T>::Some(value)=>{return Result::<T,E>::Ok(value);},}
        }}
        fn main()->u16{let item:Option<u8>=Option::<u8>::None;let err:u16=42;
            let res:Result<u8,u16>=item.ok_or(err);return payload(res,Result::<u8,u16>::Err,0);}";
    let explicit = source.replace("item.ok_or(err)", "item.ok_or::<u16>(err)");
    assert_same_mir(source, &explicit);
}

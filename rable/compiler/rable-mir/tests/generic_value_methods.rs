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
        ("fn f<V>(self:Box<T>){}", "method-local"),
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
        &format!("{BOX} fn f<T>(x:Box<T>)->T{{return x.get();}}"),
        "nongeneric copy-value function",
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

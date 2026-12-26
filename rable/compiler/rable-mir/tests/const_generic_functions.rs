use rable_mir::*;
use std::collections::BTreeSet;

fn low(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let diagnostics = low(src).unwrap_err();
    assert!(
        diagnostics.iter().any(|d| d.message.contains(needle)),
        "{src}: expected {needle:?}, got {diagnostics:?}"
    );
}

#[test]
fn exact_const_keys_deduplicate_aliases_and_preserve_type_only_names() {
    let src = r#"
        const CAP:u64=4;
        const SAME:u64=2+2;
        #[total] fn capacity<const N:u64>() -> u64 ensures {result==N} {return N;}
        #[total] fn tagged<T,const N:u64>(x:T)->T {return x;}
        #[total] fn order<const N:u64,const M:u64>() -> u64{return N;}
        #[total] fn old_style<T>(x:T)->T{return x;}
        fn main()->u64 {
            let a=capacity::<const CAP>();
            let b=capacity::<const SAME>();
            let c=capacity::<const 4>();
            let z=capacity::<const 0>();
            let q=capacity::<const 32>();
            let x=tagged::<u16,const 4>(3);
            let y=tagged::<i16,const 4>(-3);
            let t=tagged::<u16,const 5>(3);
            let m=order::<const 1,const 2>();
            let n=order::<const 2,const 1>();
            return old_style::<u64>(a+b+c+z+q+m+n);
        }
    "#;
    let p = low(src).unwrap();
    let names = p
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .collect::<BTreeSet<_>>();
    assert_eq!(names.len(), 10);
    for expected in [
        "__rable_mono_fn_const_8_capacity_0_1_c0",
        "__rable_mono_fn_const_8_capacity_0_1_c4",
        "__rable_mono_fn_const_8_capacity_0_1_c32",
        "__rable_mono_fn_const_6_tagged_1_1_t3_u16_c4",
        "__rable_mono_fn_const_6_tagged_1_1_t3_i16_c4",
        "__rable_mono_fn_const_6_tagged_1_1_t3_u16_c5",
        "__rable_mono_fn_const_5_order_0_2_c1_c2",
        "__rable_mono_fn_const_5_order_0_2_c2_c1",
        "__rable_mono_fn_9_old_style_u64",
    ] {
        assert!(names.contains(expected), "{expected}: {names:?}");
    }
    assert_eq!(p, low(src).unwrap());
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}

#[test]
fn forwarding_binds_array_extent_contract_value_and_nominal_constructor() {
    let p = low(r#"
      const N:u64=3;
      struct Store<T,const M:u64>{data:[T;M],fixed:[u8;N],tag:u64}
      #[total] fn size<const K:u64>()->u64 ensures {result==K}{return K;}
      #[total] fn make<T,const N:u64>(x:[T;N])->Store<T,const N>
        ensures {result.tag==N}
      {return new Store<T,const N>{data:x,fixed:[1,2,3],tag:size::<const N>()};}
      fn main()->u64{let a=make::<u16,const 2>([3,4]);return a.tag;}
    "#)
    .unwrap();
    let make = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_const_4_make"))
        .unwrap();
    assert_eq!(
        make.locals[make.params[0]].ty,
        Ty::Array(Box::new(Ty::U16), 2)
    );
    let Ty::Record { fields, .. } = &make.ret else {
        panic!()
    };
    assert_eq!(fields[0].1, Ty::Array(Box::new(Ty::U16), 2));
    assert_eq!(fields[1].1, Ty::Array(Box::new(Ty::U8), 3)); // record-global N, not caller's N
    assert!(
        p.functions
            .iter()
            .any(|f| f.name == "__rable_mono_fn_const_4_size_0_1_c2")
    );
}

#[test]
fn invalid_const_functions_fail_closed_even_when_unused() {
    for (src, needle) in [
        ("fn main<const N:u64>(){}", "generic main"),
        ("fn f<T,const T:u64>(){}", "duplicate generic"),
        ("fn f<T,A,B,C,const N:u64>(){}", "total type and const"),
        ("fn f<const N:u64>(N:u64){}", "shadows a const parameter"),
        (
            "fn f<const N:u64>(){let N:u64=0;}",
            "shadows a const parameter",
        ),
        ("fn f<const N:u64>(){N=0;}", "not an assignable"),
        ("fn f<const N:u64>(){let a=&N;}", "not an assignable"),
        (
            "fn f<const N:u64>()->u64 ensures {result==old(N)}{return N;}",
            "old expects",
        ),
        (
            "fn f<const N:u64>() ensures {forall N:u64 in 0..2 {true}}{}",
            "shadows a const parameter",
        ),
        (
            "fn f<const N:u64>(){for N:u64 in 0..2 {}}",
            "shadows a const parameter",
        ),
        ("fn f<const N:u64>() effects [Alloc] {}", "nonempty effects"),
        (
            "#[total] fn f<const N:u64>(){} fn main(){f();}",
            "requires explicit",
        ),
        (
            "#[total] fn f<const N:u64>(){} fn main(){f::<u64>();}",
            "explicit 'const' marker",
        ),
        (
            "#[total] fn f<T>(x:T)->T{return x;} fn main(){f::<const 4>(1);}",
            "not a standalone type",
        ),
        (
            "#[total] fn f<const N:u64>(){} fn main(){f::<const 33>();}",
            "exceeds 32",
        ),
        (
            "const C:i64=1; #[total] fn f<const N:u64>(){} fn main(){f::<const C>();}",
            "exact u64",
        ),
        (
            "#[total] fn f<const N:u64>(){} fn main(){let x:u64=1;f::<const x>();}",
            "unknown array capacity",
        ),
        (
            "#[total] fn f<const N:u64>(){} fn unused<T>(){f::<const 33>();}",
            "exceeds 32",
        ),
        (
            "#[total] fn f<const N:u64>(){f::<const N>();} fn main(){f::<const 1>();}",
            "recursive",
        ),
        (
            "#[total] fn f<const N:u64>(){f::<const 2>();} fn main(){f::<const 1>();}",
            "recursive",
        ),
        (
            "#[total] fn f<const N:u64>()->i64{return N;} fn main()->i64{return f::<const 1>();}",
            "expected I64",
        ),
    ] {
        fail(src, needle);
    }
}

#[test]
fn module_const_binder_identity_does_not_capture_import_or_other_function() {
    fn unit(path: &[&str], source: &str, offset: usize) -> ModuleUnit {
        ModuleUnit {
            path: path.iter().map(|n| n.to_string()).collect(),
            file: rable_syntax::parse_module(source).unwrap(),
            offset,
        }
    }
    let root = unit(
        &[],
        r#"
        mod a;
        use crate::a::relay;
        pub const N:u64=4;
        fn main()->u64 {let N:u64=41;return N+relay::<const 1>();}
    "#,
        0,
    );
    let child = unit(
        &["a"],
        r#"
        use crate::N;
        #[total] fn capacity<const N:u64>()->u64 ensures {result==N}{return N;}
        #[total] pub fn relay<const M:u64>()->u64 ensures {result==M}{
            return capacity::<const M>();
        }
    "#,
        500,
    );
    let flat = resolve_modules(&[root, child]).unwrap();
    let capacity = flat
        .functions
        .iter()
        .find(|f| f.name.ends_with("_capacity"))
        .unwrap();
    assert_eq!(capacity.const_generics, ["__rable_module_const_binder_0_N"]);
    let p = lower(&flat).unwrap();
    assert!(
        p.functions
            .iter()
            .any(|f| f.name.starts_with("__rable_mono_fn_const_") && f.name.ends_with("_c1"))
    );
    for source in [
        "fn f<const N:u64>(N:u64){}",
        "fn f<const N:u64>(){let N:u64=0;}",
        "fn f<const N:u64>(){for N:u64 in 0..2 {}}",
        "fn f<const N:u64>() ensures {forall N:u64 in 0..2 {true}}{}",
    ] {
        let errors = resolve_modules(&[unit(&[], source, 0)]).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|d| d.message.contains("shadows a const parameter")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn phantom_const_changes_canonical_mir_even_when_body_does_not_use_it() {
    fn encoded(n: usize) -> Vec<u8> {
        let p=low(&format!("#[total] fn tagged<T,const N:u64>(x:T)->T{{return x;}} fn main()->u16{{return tagged::<u16,const {n}>(1);}}")).unwrap();
        encode_program(&p).unwrap()
    }
    assert_eq!(encoded(0), encoded(0));
    assert_ne!(encoded(0), encoded(1));
    assert_ne!(encoded(31), encoded(32));
}

#[test]
fn aggregate_const_phantom_and_zero_length_keep_exact_layout_gates() {
    let p = low(r#"
      struct Pair{left:u8,right:u8}
      #[total] fn pack<T,const N:u64>(v:T)->T{return v;}
      fn main()->u8{
        let p=new Pair{left:1,right:2};
        let q=pack::<Pair,const 0>(p);
        return q.left;
      }
    "#)
    .unwrap();
    assert!(
        p.functions
            .iter()
            .any(|f| f.name.starts_with("__rable_mono_fn_const_4_pack") && f.name.ends_with("_c0"))
    );
    fail(
        "struct Bad{cells:[u8;32],tag:u8} #[total] fn f<T,const N:u64>()->u64{return N;} fn main()->u64{return f::<Bad,const 0>();}",
        "layout",
    );
}

#[test]
fn const_inference_matches_explicit_types_and_capacities_in_mir() {
    use rable_syntax::{ConstArgument, ExprKind, StmtKind, Type};
    let source = "
        struct Box<T>{value:T}
        const CAP:u64=2;
        #[total] fn count<T,const N:u64>(x:[T;N])->u64{return N;}
        #[total] fn length<const N:u64>(x:[u8;N])->u64{return N;}
        #[total] fn boxed<T,const N:u64>(x:[Box<T>;N])->u64{return N;}
        #[total] fn sizes<T,const N:u64,const M:u64>(x:[T;M],y:[T;N])->u64{return N;}
        #[total] fn a(x:[u16;CAP])->u64{return count(x);}
        #[total] fn b(x:[u16;2])->u64{return count(x);}
        #[total] fn c(x:[u8;0])->u64{return length(x);}
        #[total] fn d(x:[Box<u8>;CAP])->u64{return boxed(x);}
        #[total] fn e(x:[u8;2],y:[u8;3])->u64{return sizes(x,y);}
    ";
    let inferred = low(source).unwrap();
    let mut ast = rable_syntax::parse(source).unwrap();
    let cap = |n| Type::ConstArg(ConstArgument::Literal(n));
    let args = [
        vec![Type::U16, cap(2)],
        vec![Type::U16, cap(2)],
        vec![cap(0)],
        vec![Type::U8, cap(2)],
        vec![Type::U8, cap(3), cap(2)],
    ];
    for (f, args) in ast.functions[4..].iter_mut().zip(args) {
        let StmtKind::Return(Some(e)) = &mut f.body[0].kind else {
            panic!()
        };
        let ExprKind::Call(name, value_args) = &e.kind else {
            panic!()
        };
        e.kind = ExprKind::GenericCall {
            name: name.clone(),
            type_args: args,
            args: value_args.clone(),
        };
    }
    assert_eq!(inferred, lower(&ast).unwrap());
    // Five callers, but only four specializations: named and literal CAP agree.
    assert_eq!(inferred.functions.len(), 9);
}

#[test]
fn const_inference_requires_complete_array_evidence_and_existing_layout() {
    let decl = "struct Box<T>{value:T} struct Other<T>{value:T}
        struct Buffer<T,const N:u64>{data:[T;N]} const CAP:u64=2;
        #[total] fn count<T,const N:u64>(a:[T;N])->u64{return N;}
        #[total] fn both<T,const N:u64>(a:[T;N],b:[T;N])->u64{return N;}
        #[total] fn typed<T,const N:u64>(a:[Box<T>;N],v:T)->u64{return N;}
        #[total] fn length<const N:u64>(a:[u8;N])->u64{return N;}
        #[total] fn phantom<const N:u64>(x:u8)->u64{return N;}
        #[total] fn buffer<T,const N:u64>(a:Buffer<T,const N>)->u64{return N;}";
    for (body, needle) in [
        ("fn f(a:[u8;CAP],b:[u8;2])->u64{return both(a,b);}", ""),
        (
            "fn f(a:[u8;2],b:[u8;3])->u64{return both(a,b);}",
            "conflicting capacity evidence",
        ),
        (
            "fn f(a:[u8;2],b:[i8;2])->u64{return both(a,b);}",
            "conflicting type evidence",
        ),
        (
            "fn f(a:[Other<u8>;2],v:u8)->u64{return typed(a,v);}",
            "cannot infer const parameter",
        ),
        (
            "fn f()->u64{return length([1,2]);}",
            "cannot infer const parameter",
        ),
        (
            "fn f()->u64{return count([1,2]);}",
            "cannot infer type parameter",
        ),
        (
            "fn f()->u64{return phantom(1);}",
            "cannot infer const parameter",
        ),
        (
            "fn f(a:Buffer<u8,const 2>)->u64{return buffer(a);}",
            "cannot infer type parameter",
        ),
        (
            "fn f(a:[u8;33])->u64{return length(a);}",
            "const generic capacity exceeds 32",
        ),
        (
            "fn f(a:[u8;17])->u64{return length(a);}",
            "callee parameter",
        ),
        ("fn f(a:[Box<u8>;32])->u64{return count(a);}", ""),
        ("fn f(a:[u8;0])->u64{return length(a);}", ""),
        (
            "fn f(a:[u8;2])->u64{{let a=[1,2];return length(a);}}",
            "cannot infer const parameter",
        ),
        (
            "#[total] fn f<T,const N:u64>(a:[T;N])->u64{return count(a);}",
            "requires explicit type arguments",
        ),
    ] {
        let src = format!("{decl} {body}");
        if needle.is_empty() {
            low(&src).unwrap();
        } else {
            fail(&src, needle);
        }
    }
}

#[test]
fn const_inference_respects_module_const_aliases_and_binder_order() {
    use rable_syntax::parse_module;
    let a = "pub const N:u64=2; #[total] pub fn count<T,const N:u64>(a:[T;N])->u64{return N;}";
    let main = "mod a; use crate::a::N as CAP; use crate::a::count;
        #[total] fn sample(a:[u16;CAP])->u64{return count(a);}";
    let units = [
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: parse_module(main).unwrap(),
        },
        ModuleUnit {
            path: vec!["a".into()],
            offset: 1000,
            file: parse_module(a).unwrap(),
        },
    ];
    let inferred = lower(&resolve_modules(&units).unwrap()).unwrap();
    let explicit = main.replace("count(a)", "count::<u16,const CAP>(a)");
    let units = [
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: parse_module(&explicit).unwrap(),
        },
        ModuleUnit {
            path: vec!["a".into()],
            offset: 1000,
            file: parse_module(a).unwrap(),
        },
    ];
    assert_eq!(inferred, lower(&resolve_modules(&units).unwrap()).unwrap());
}

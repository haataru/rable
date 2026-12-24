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

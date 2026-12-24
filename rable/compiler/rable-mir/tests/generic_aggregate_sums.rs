use rable_mir::*;
use std::collections::BTreeSet;

fn lower_src(s: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(s).expect("fixture parses"))
}
fn fail(s: &str, needle: &str) {
    let errors = lower_src(s).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?} in {s}"
    );
}
fn nominal_name(t: &Ty) -> &str {
    match t {
        Ty::Enum { name, .. } | Ty::Sum { name, .. } => name,
        _ => panic!("expected enum"),
    }
}
const DEFS: &str = "struct Handle<T>{value:T} struct Slot{generation:u8,handle:Handle<u16>} enum Option<T>{None,Some(T)} enum Result<T,E>{Ok(T),Err(E)} const CAP:u64=2;";

#[test]
fn actual_result_record_contract_and_owned_match_exact_types() {
    let s = format!(
        r#"
       {DEFS}
       #[total] fn create(h:Slot)->Result<Slot,bool>
          ensures {{is_variant(result,Result::<Slot,bool>::Ok)&&payload(result,Result::<Slot,bool>::Ok,0).handle.value==old(h).handle.value}}
       {{return Result::<Slot,bool>::Ok(h);}}
       #[total] fn get(r:Result<Slot,bool>)->u16
          requires {{is_variant(r,Result::<Slot,bool>::Ok)}}
          ensures {{result==payload(old(r),Result::<Slot,bool>::Ok,0).handle.value}}
       {{
            match r {{
                Result::<Slot,bool>::Ok(h)=>{{return h.handle.value;}},
                Result::<Slot,bool>::Err(flag)=>{{return 0;}},
            }}
       }}
       fn main()->u16 {{
            let mut slot=new Slot{{generation:1,handle:new Handle<u16>{{value:42}}}};
            let response=create(slot);
            slot.handle.value=0;
            return get(response);
       }}
    "#
    );
    let p = lower_src(&s).unwrap();
    let t = &p.functions[0].ret;
    assert_eq!(t, &p.functions[1].locals[0].ty);
    assert_eq!(t.sum_layout().unwrap().words, 4);
    assert_eq!(
        nominal_name(t),
        "__rable_mono_enum_agg_6_Result_2_7_r4_Slot_4_bool"
    );
    assert!(
        matches!(t,Ty::Sum{variants,..} if matches!(&variants[0].1[0],Ty::Record{name,..} if name=="Slot"))
    );
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
    assert_eq!(
        encode_program(&lower_src(&s).unwrap()).unwrap(),
        encode_program(&p).unwrap()
    );
}

#[test]
fn scalar_record_and_array_parameter_identity_exact_including_zero_length() {
    let s = format!(
        r#"
        {DEFS}
        struct Other{{value:u16}}
        fn f(a:Option<u16>,b:Option<Handle<u16>>,c:Option<Other>,
             d:Option<[Handle<u16>;2]>,e:Option<[Handle<u16>;CAP]>,
             f:Option<[Handle<u16>;0]>,g:Option<[u16;2]>,
             h:Option<[u16;0]>,i:Option<Handle<i16>>,j:Option<[Handle<i16>;2]>){{}}
    "#
    );
    let p = lower_src(&s).unwrap();
    let f = &p.functions[0];
    let names = f
        .params
        .iter()
        .map(|id| nominal_name(&f.locals[*id].ty))
        .collect::<Vec<_>>();
    assert_eq!(names[0], "__rable_mono_enum_6_Option_u16");
    assert_eq!(names[3], names[4]);
    assert_eq!(names.iter().copied().collect::<BTreeSet<_>>().len(), 9);
    for id in &f.params {
        assert!(f.locals[*id].ty.sum_layout().is_some());
    }
    assert_eq!(f.locals[f.params[5]].ty.sum_layout().unwrap().words, 1);
    assert_eq!(f.locals[f.params[7]].ty.sum_layout().unwrap().words, 1);
    // Flat names resembling encoding tags do not alias structural arrays;
    // distinct concrete generic records with same layout stay distinct.
    let p=lower_src("enum O<T>{A} struct a2_3_u16{x:u16} fn f(a:O<a2_3_u16>,b:O<[u16;2]>,c:O<[u16;0]>,d:O<[u8;0]>){}").unwrap();
    assert_eq!(
        p.functions[0]
            .params
            .iter()
            .map(|id| nominal_name(&p.functions[0].locals[*id].ty))
            .collect::<BTreeSet<_>>()
            .len(),
        4
    );
}

#[test]
fn generic_array_constructor_payload_copy_and_named_capacity() {
    let s = format!(
        r#"
        {DEFS}
        #[total] fn pack(x:[u16;CAP])->Option<[u16;CAP]>
           ensures {{is_variant(result,Option::<[u16;CAP]>::Some)&&payload(result,Option::<[u16;CAP]>::Some,0)[1]==old(x)[1]}}
        {{return Option::<[u16;CAP]>::Some(x);}}
        #[total] fn slots(x:[Slot;CAP])->Option<[Slot;CAP]> {{return Option::<[Slot;CAP]>::Some(x);}}
        fn main()->u16 {{
           let mut a:[u16;CAP]=[1,42];
           let saved=pack(a);
           a[1]=0;
           let no=Option::<[Slot;0]>::Some([]);
           match saved {{
             Option::<[u16;2]>::None=>{{return 0;}},
             Option::<[u16;CAP]>::Some(v)=>{{return v[1];}},
           }}
        }}
    "#
    );
    let p = lower_src(&s).unwrap();
    assert_eq!(p.functions[0].ret.sum_layout().unwrap().words, 3);
    assert_eq!(p.functions[1].ret.sum_layout().unwrap().words, 5);
    assert!(p.functions[2].locals.iter().any(|l| {
        l.ty.sum_layout()
            .is_some_and(|x| x.words == 1 && !x.scalar_only)
    }));
}

#[test]
fn wrong_kind_nominal_and_width_or_phantom_layout_rejected() {
    for (source, needle) in [
        ("enum O<T>{A} fn f(x:O<[u64;33]>){}", "length exceeds 32"),
        (
            "struct R{data:[u64;16],flag:bool} enum O<T>{A} fn f(x:O<[R;2]>){}",
            "invalid bounded owned layout",
        ),
        (
            "struct R{data:[u64;16],flag:bool} enum O<T>{Some(T)} fn f(x:O<[R;2]>){}",
            "invalid bounded owned layout",
        ),
        (
            "struct R{x:[R;0]} enum O<T>{A} fn f(x:O<[R;0]>){}",
            "recursive record layout",
        ),
        (
            "enum O<T>{A} enum E{B} fn f(x:O<E>){}",
            "generic sum arguments",
        ),
        ("enum O<T>{A} fn f(x:O<O<u64>>){}", "generic sum arguments"),
        (
            "enum O<T>{A} fn f(x:O<&[u64;0]>){}",
            "generic sum arguments",
        ),
        (
            "enum O<T>{A} fn f(x:O<[[u64;0];0]>){}",
            "generic sum arguments",
        ),
        (
            "enum O<T>{A} fn f(x:O<[Missing;0]>){}",
            "generic sum arguments",
        ),
        (
            "struct R{x:u8} enum O<T>{Some(T)} fn f(x:O<R>){let y=payload(x,O::<[R;1]>::Some,0);}",
            "expected enum",
        ),
        (
            "struct R{x:u8} struct S{x:u8} enum O<T>{A} fn f(x:O<R>,y:O<S>)->bool{return x==y;}",
            "expected Enum",
        ),
        (
            "enum O<T>{Some(T)} fn f(x:O<[u64;31]>)->bool{return is_variant(x,O::<[u64;31]>::Some);}",
            "",
        ), // exact width is admitted, below test
        (
            "enum O<T>{Some(T)} fn f(x:O<[u64;32]>){}",
            "exceeds 32 flattened words",
        ),
        (
            "enum O<T>{Some(T)} #[total] fn f(x:O<[u64;31]>)->O<[u64;31]>{return x;}",
            "exceeds 32 flattened ABI words",
        ),
        (
            "enum O<T>{Some(T)} struct R{x:u8} struct G<T>{value:T} fn f(x:G<O<R>>){}",
            "generic record arguments",
        ),
        (
            "struct R{x:u8} #[total] fn id<T>(v:T)->T{return v;} #[total] fn f(x:R)->R{return id::<R>(x);}",
            "",
        ),
        (
            "enum O<T>{Some(T)} #[total] fn f<T>(x:O<T>){} fn g(x:O<u64>){f::<O<u64>>(x);}",
            "generic sum argument has invalid bounded owned layout",
        ),
    ] {
        if needle.is_empty() {
            lower_src(source).unwrap();
        } else {
            fail(source, needle);
        }
    }
}

#[test]
fn explicit_aliases_resolve_same_exact_module_nominal() {
    let root = ModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_module(
            r#"
      mod types;
      use crate::types::Handle as H;
      use crate::types::Handle as Alias;
      use crate::types::Maybe as O;
      use crate::types::Maybe as OptionAlias;
      use crate::types::CAP;
      fn f(a:O<[H<u8>;CAP]>,b:OptionAlias<[Alias<u8>;2]>)->bool{
        return is_variant(a,OptionAlias::<[Alias<u8>;2]>::None)
            || is_variant(b,O::<[H<u8>;CAP]>::None);
      }
    "#,
        )
        .unwrap(),
    };
    let child = ModuleUnit {
        path: vec!["types".into()],
        offset: 1000,
        file: rable_syntax::parse_module(
            "pub const CAP:u64=2; pub struct Handle<T>{value:T} pub enum Maybe<T>{None,Some(T)}",
        )
        .unwrap(),
    };
    let mut units = vec![root, child];
    let p = lower(&resolve_modules(&units).unwrap()).unwrap();
    let f = &p.functions[0];
    assert_eq!(f.locals[0].ty, f.locals[1].ty);
    assert_eq!(f.locals[0].ty.sum_layout().unwrap().words, 3);
    units.reverse();
    assert_eq!(p, lower(&resolve_modules(&units).unwrap()).unwrap());
}

#[test]
fn generic_aggregate_name_budget_and_source_prefix_protection() {
    let long = "A".repeat(4100);
    fail(
        &format!("struct {long}{{x:u8}} enum O<T>{{A}} fn f(x:O<{long}>){{}}"),
        "name exceeds 4096 bytes",
    );
    let mut p = rable_syntax::parse("struct R{x:u8} enum O<T>{A} fn f(x:O<R>){}").unwrap();
    p.structs[0].name = "__rable_mono_enum_agg_1_O_1_4_r1_R".into();
    assert!(
        lower(&p)
            .unwrap_err()
            .iter()
            .any(|d| d.message.contains("reserved compiler prefix"))
    );
}

#[test]
fn scalar_generic_function_may_resolve_owned_sum_result_after_substitution() {
    let source = r#"
      struct H<T>{v:T}
      enum O<T>{None,Some(T)}
      #[total] fn make<T>(x:T)->O<H<T>>
        ensures {is_variant(result,O::<H<T>>::Some)&&payload(result,O::<H<T>>::Some,0).v==old(x)}
      {return O::<H<T>>::Some(new H<T>{v:x});}
      fn main()->u8{return payload(make::<u8>(42),O::<H<u8>>::Some,0).v;}
    "#;
    let p = lower_src(source).unwrap();
    let helper = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    assert!(helper.name.ends_with("_u8"));
    assert!(nominal_name(&helper.ret).contains("rable_mono_1_H_u8"));
    assert_eq!(helper.ret.sum_layout().unwrap().words, 2);
    // Placeholder validation may never admit an ill-typed actual body.
    fail(
        "struct H<T>{v:T} enum O<T>{Some(T)} #[total] fn bad<T>(x:T)->O<H<T>>{return O::<H<T>>::Some(new H<T>{v:true});} fn main()->u8{return payload(bad::<u8>(42),O::<H<u8>>::Some,0).v;}",
        "expected U8",
    );
    // Malformed structural shapes are still rejected without discovery.
    fail(
        "enum O<T>{A} #[total] fn bad<T>(x:O<[Missing;0]>){} fn f(){}",
        "generic sum arguments",
    );
}

#[test]
fn aggregate_instances_share_nominal_budget_and_reuse_exact_types() {
    let mut source = String::from("enum O<T>{A}");
    for i in 0..256 {
        source.push_str(&format!("struct R{i}{{x:u8}} fn f{i}(x:O<R{i}>){{}}"));
    }
    source.push_str("fn reuse(x:O<R0>){}");
    lower_src(&source).unwrap();
    source.push_str("struct Extra{x:u8} fn too_many(x:O<Extra>){}");
    fail(&source, "monomorphization limit 256");
}

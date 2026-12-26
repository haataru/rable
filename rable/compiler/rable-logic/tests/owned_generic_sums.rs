//! Verify concrete instances, not generic templates or flattened shape guesses.
use rable_logic::{Verdict, check_portable, generate_portable, verify};
use rable_mir::{
    Local, ModuleUnit, Program, Ty, decode_program, encode_program, lower, resolve_modules,
};
const TYPES: &str = "struct Handle{generation:u16,live:bool} enum Option<T>{None,Some(T)} enum Result<T,E>{Ok(T),Err(E)}";
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn good(src: &str) -> Program {
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
    p
}
#[test]
fn result_owned_handle_verified_old_and_copy_through_match() {
    good(&format!(
        "{TYPES} #[total] fn pack(x:Handle)->Result<Handle,bool> ensures{{is_variant(result,Result::<Handle,bool>::Ok)&&payload(result,Result::<Handle,bool>::Ok,0).generation==old(x).generation}}{{return Result::<Handle,bool>::Ok(x);}} fn f(a:Handle)->u16 ensures{{result==a.generation}}{{let mut b=a;let r=pack(b);b.generation=0;match r{{Result::<Handle,bool>::Ok(h)=>{{return h.generation;}},Result::<Handle,bool>::Err(e)=>{{return 0;}},}}}}"
    ));
}
#[test]
fn option_record_array_has_precise_bound_relative_cell_and_old_value() {
    good(&format!(
        "{TYPES} const CAP:u64=2; #[total] fn f(r:Option<[Handle;CAP]>,i:u64)->u16 requires{{is_variant(r,Option::<[Handle;CAP]>::Some)&&i<CAP}} ensures{{result==payload(old(r),Option::<[Handle;CAP]>::Some,0)[i].generation}}{{let mut v=payload(r,Option::<[Handle;CAP]>::Some,0);let q=v[i];v[i]=new Handle{{generation:0,live:false}};return q.generation;}}"
    ));
}
#[test]
fn option_concrete_generic_record_and_empty_array_payload() {
    good(
        "struct Box<T>{value:T} enum Option<T>{None,Some(T)} fn f(x:u8)->u8 ensures{result==x}{let r=Option::<Box<u8>>::Some(new Box<u8>{value:x});return payload(r,Option::<Box<u8>>::Some,0).value;} fn empty()->u64 ensures{result==0}{return payload(Option::<[Box<u8>;0]>::Some([]),Option::<[Box<u8>;0]>::Some,0).len();}",
    );
}
#[test]
fn same_shape_distinct_types_extents_and_scalar_signedness_stay_nominal() {
    let p = good(
        "struct A{x:i8} struct B{x:i8} enum Option<T>{None,Some(T)} fn f(a:Option<A>,b:Option<B>,c:Option<[A;0]>,d:Option<[B;0]>,e:Option<[A;1]>,i:Option<i8>,u:Option<u8>,again:Option<A>)->bool{return is_variant(a,Option::<A>::None);}",
    );
    let f = &p.functions[0];
    let types = f
        .params
        .iter()
        .map(|id| &f.locals[*id].ty)
        .collect::<Vec<_>>();
    assert_eq!(types[0], types[7]);
    for i in 0..7 {
        for j in i + 1..7 {
            assert_ne!(types[i], types[j]);
        }
    }
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
    // Independently verify global nominal identity even for dead MIR
    // annotations, where neither zero-width payload has a storage cell.
    let mut bad = p.clone();
    let mut wrong = types[3].clone();
    let Ty::Sum { name, .. } = &mut wrong else {
        unreachable!()
    };
    let Ty::Sum { name: prior, .. } = types[2] else {
        unreachable!()
    };
    *name = prior.clone();
    bad.functions[0].locals.push(Local {
        name: "dead_alias".into(),
        ty: wrong,
        mutable: false,
    });
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn concrete_failed_contract_has_active_named_nested_witness() {
    let p = mir(&format!(
        "{TYPES} fn bad(r:Option<[Handle;2]>)->u16 requires{{is_variant(r,Option::<[Handle;2]>::Some)&&payload(r,Option::<[Handle;2]>::Some,0)[0].generation==7&&!payload(r,Option::<[Handle;2]>::Some,0)[0].live&&payload(r,Option::<[Handle;2]>::Some,0)[1].generation==9&&payload(r,Option::<[Handle;2]>::Some,0)[1].live}} ensures{{result==0}}{{return payload(r,Option::<[Handle;2]>::Some,0)[0].generation;}}"
    ));
    let r = verify(&p);
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("r".into(), "Some".into()),
            ("r.Some.0[0].generation".into(), "7".into()),
            ("r.Some.0[0].live".into(), "false".into()),
            ("r.Some.0[1].generation".into(), "9".into()),
            ("r.Some.0[1].live".into(), "true".into())
        ]
    );
}
#[test]
fn independent_portable_proof_does_not_transfer_across_nominal_instantiation() {
    let source = "struct A{x:i64} struct B{x:i64} enum Option<T>{None,Some(T)} #[total] fn f(r:Option<A>)->i64 requires{is_variant(r,Option::<A>::Some)} ensures{result==payload(old(r),Option::<A>::Some,0).x}{return payload(r,Option::<A>::Some,0).x;}";
    let a = good(source);
    let b = good(
        &source
            .replace("Option<A>", "Option<B>")
            .replace("Option::<A>", "Option::<B>"),
    );
    let proof = generate_portable(&a).expect("aggregate generic linear proof");
    assert!(check_portable(&a, &proof).is_ok());
    assert!(check_portable(&b, &proof).is_err());
}
#[test]
fn module_aliases_canonicalize_concrete_type_before_proof_admission() {
    let root=ModuleUnit{path:vec![],offset:0,file:rable_syntax::parse_module("mod types; use crate::types::Handle as Local; use crate::types::Handle as Alias; use crate::types::Option as Maybe; use crate::types::Option as Other; fn f(a:Local)->u16 ensures{result==a.generation}{let x=Maybe::<Local>::Some(a);return payload(x,Other::<Alias>::Some,0).generation;}").unwrap()};
    let types = ModuleUnit {
        path: vec!["types".into()],
        offset: 1000,
        file: rable_syntax::parse_module(
            "pub struct Handle{generation:u16} pub enum Option<T>{None,Some(T)}",
        )
        .unwrap(),
    };
    let p = lower(&resolve_modules(&[root, types]).expect("resolve aliased module"))
        .expect("lower concrete module");
    assert!(verify(&p).verified.is_some());
}
#[test]
fn option_direct_nested_payload_proves_exact_inner_value() {
    // The previously unsupported direct Option<Inner> is now a bounded
    // nested sum. Prove an actual selected value through both tag guards,
    // rather than merely removing the old layout rejection.
    good(
        "enum Option<T>{None,Some(T)} enum Inner{A(u8)} fn f(x:Option<Inner>)->bool{return true;}",
    );
    let p = good(
        "enum Option<T>{None,Some(T)} enum Inner{Empty,A(u8)}
         #[total] fn f(x:Option<Inner>)->u8
         requires{is_variant(x,Option::<Inner>::Some)&&is_variant(payload(x,Option::<Inner>::Some,0),Inner::A)}
         ensures{result==payload(payload(old(x),Option::<Inner>::Some,0),Inner::A,0)}
         {let inner=payload(x,Option::<Inner>::Some,0);return payload(inner,Inner::A,0);}",
    );
    let f = &p.functions[0];
    let ty = &f.locals[f.params[0]].ty;
    assert_eq!(ty.sum_layout().unwrap().words, 3);
    assert!(!ty.sum_layout().unwrap().scalar_only);
}
#[test]
fn unsupported_generic_aggregate_arguments_and_wrong_nominal_payloads_fail_closed() {
    for src in [
        "enum Option<T>{None,Some(T)} fn f(x:Option<&[u8;2]>)->bool{return true;}",
        // Direct payload-bearing sums are permitted, but not through array
        // elements (even at zero length), unit enums, or a recursive layout.
        "enum Option<T>{None,Some(T)} enum Inner{A(u8)} fn f(x:Option<[Inner;0]>)->bool{return true;}",
        "enum Option<T>{None,Some(T)} enum Inner{A} fn f(x:Option<Inner>)->bool{return true;}",
        "enum Option<T>{None,Some(T)} enum Inner{A(Inner)} fn f(x:Option<Inner>)->bool{return true;}",
        "enum Option<T>{None,Some(T)} fn f(x:Option<[u8;32]>)->bool{return true;}",
        "struct A{x:i64} struct B{x:i64} enum Option<T>{None,Some(T)} fn f(a:Option<A>)->i64{return payload(a,Option::<B>::Some,0).x;}",
        "struct A{x:i64} struct B{x:i64} enum Option<T>{None,Some(T)} fn f(a:Option<[A;0]>)->u64{return payload(a,Option::<[B;0]>::Some,0).len();}",
    ] {
        let ast = rable_syntax::parse(src).expect("negative syntax fixture");
        assert!(lower(&ast).is_err(), "unexpected lower success: {src}");
    }
}

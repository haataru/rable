use rable_logic::canonical_pure::{CanonicalPureError, MAX_PURE_FUEL, verify_canonical_pure};
use rable_mir::canonical_program::{CallKind, lower_source};
use rable_semantics::{Outcome, Value as OrdinaryValue, byte_vec::Value, execute};

const SOURCE: &str = r#"
#[verified] #[total] fn rate(n:u64)->u64 ensures {result==0||result==73}
{if n==1{return n*73;}else{return 0;}}
#[verified] fn main()->u64 effects [Alloc] ensures {result==0||result==73}
{
    let mut v:Vec<u8>=vec_empty::<u8>();
    let ok:bool=vec_try_reserve(&mut v,1);
    if ok {} else {vec_drop(v);return 0;}
    let pushed:bool=vec_try_push(&mut v,42);
    if pushed {} else {vec_drop(v);return 0;}
    let count:u64=vec_len(&v);
    let code:u64=score(count);
    vec_drop(v);
    return code;
}
#[verified] #[total] fn score(n:u64)->u64 ensures {result==0||result==73}
{return rate(n);}
"#;
#[test]
fn exact_ordinary_proof_dynamic_scalar_args_and_metered_nested_mir() {
    let graph = lower_source(SOURCE).unwrap();
    let checked = verify_canonical_pure(&graph).unwrap();
    assert!(std::ptr::eq(checked.graph(), &graph));
    assert_eq!(checked.ordinary_proof().program(), graph.pure_program());
    let site = *graph
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::ResourceToPure)
        .unwrap();
    for (n, expected) in [(0, 0), (1, 73), (2, 0), (u64::MAX, 0)] {
        let observed = checked
            .evaluate_call(site, &[Value::U64(n)], MAX_PURE_FUEL)
            .unwrap();
        assert_eq!(observed.site, site);
        assert_eq!(observed.arguments, [Value::U64(n)]);
        assert_eq!(observed.result, Value::U64(expected));
        assert!(observed.used_fuel > 1 && observed.used_fuel < MAX_PURE_FUEL);
        assert_eq!(
            checked
                .evaluate(site.callee, &[Value::U64(n)], observed.used_fuel)
                .unwrap(),
            (Value::U64(expected), observed.used_fuel)
        );
        assert!(matches!(
            checked.evaluate(site.callee, &[Value::U64(n)], observed.used_fuel - 1),
            Err(CanonicalPureError::Fuel)
        ));
        assert_eq!(
            execute(
                checked.ordinary_proof().program(),
                "score",
                &[OrdinaryValue::U64(n)],
                observed.used_fuel
            ),
            Outcome::Returned(OrdinaryValue::U64(expected))
        );
    }
}
#[test]
fn wrong_sites_types_and_unproved_pure_contract_never_admit() {
    let graph = lower_source(SOURCE).unwrap();
    let checked = verify_canonical_pure(&graph).unwrap();
    let site = *graph
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::ResourceToPure)
        .unwrap();
    let mut forged = site;
    forged.operation += 1;
    assert!(matches!(
        checked.evaluate_call(forged, &[Value::U64(1)], 1000),
        Err(CanonicalPureError::UnknownSite)
    ));
    assert!(matches!(
        checked.evaluate(0, &[Value::U64(1)], 1000),
        Err(CanonicalPureError::UnknownSite)
    ));
    for args in [
        vec![],
        vec![Value::U8(1)],
        vec![Value::Bool(true)],
        vec![Value::Unit],
        vec![Value::U64(1), Value::U64(2)],
    ] {
        assert!(matches!(
            checked.evaluate_call(site, &args, 1000),
            Err(CanonicalPureError::Signature)
        ));
    }
    assert!(matches!(
        checked.evaluate_call(site, &[Value::U64(1)], 0),
        Err(CanonicalPureError::Fuel)
    ));
    assert!(matches!(
        checked.evaluate_call(site, &[Value::U64(1)], MAX_PURE_FUEL + 1),
        Err(CanonicalPureError::Fuel)
    ));
    let bad = SOURCE.replacen("result==0||result==73", "result==74", 1);
    let graph = lower_source(&bad).unwrap();
    assert!(matches!(
        verify_canonical_pure(&graph),
        Err(CanonicalPureError::OrdinaryProof(_))
    ));
}
#[test]
fn full_width_pure_return_not_linux_exit_byte() {
    let source = r#"
#[verified] #[total] fn identity(x:u64)->u64 ensures {result==x} {return x;}
#[verified] fn main()->u64 effects [Alloc] ensures {result==18446744073709551615}
{let v:Vec<u8>=vec_empty::<u8>();let answer:u64=identity(18446744073709551615);vec_drop(v);return answer;}
"#;
    let graph = lower_source(source).unwrap();
    let checked = verify_canonical_pure(&graph).unwrap();
    let site = *graph
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::ResourceToPure)
        .unwrap();
    assert_eq!(
        checked
            .evaluate_call(site, &[Value::U64(u64::MAX)], 1000)
            .unwrap()
            .result,
        Value::U64(u64::MAX)
    );
}

#![cfg(all(
    feature = "own-o0-effects-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
// Normal dependency library compiled without cfg(test). Unlinked data only.
use rable_codegen::{
    OwnO0Error, OwnO0HeapDescriptor, OwnO0HeapObject, OwnO0HeapObjectRoute as Route,
    OwnO0HeapProof as Proof, compile_experimental_own_heap_object,
};
use rable_logic::heap_map_proof::{verify_set, verify_typed, verify_with_tier};
use rable_mir::heap_map_graph::HeapMapTier;
const W64: &str = include_str!("../src/heap_map_gate_fixtures/wide_grow64.rb");
const MAP: &str = include_str!("../src/heap_map_gate_fixtures/typed_i16_bool_peer.rb");
const SET: &str = include_str!("../src/heap_map_gate_fixtures/set_i16_bool_collision.rb");
fn et_rel(a: &OwnO0HeapObject<'_>) {
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(&a.bytes()[16..18], &1u16.to_le_bytes());
    assert_eq!(&a.bytes()[18..20], &62u16.to_le_bytes());
}
#[test]
fn exact_normal_original_tiered_map_object_no_tier_override() {
    let p = verify_with_tier(W64, HeapMapTier::Slots64).unwrap();
    let a = compile_experimental_own_heap_object(Proof::LegacyMap(&p), Route::LegacyMap).unwrap();
    et_rel(&a);
    assert_eq!(a.route(), Route::LegacyMap);
    assert_eq!(a.tier(), HeapMapTier::Slots64);
    assert_eq!(a.reference_rows(), p.histories().len());
    assert!(matches!(
        a.machine_descriptor().unwrap(),
        OwnO0HeapDescriptor::Map(_)
    ));
    let other = verify_with_tier(W64, HeapMapTier::Slots64).unwrap();
    assert!(matches!(
        a.check_binding(Proof::LegacyMap(&other), Route::LegacyMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(
        a.check_binding(Proof::LegacyMap(&p), Route::LegacyMap)
            .is_ok()
    );
    assert!(matches!(
        compile_experimental_own_heap_object(Proof::LegacyMap(&p), Route::TypedMap),
        Err(OwnO0Error::RouteRejected(_))
    ));
}
#[test]
fn exact_normal_typed_map_and_set_original_proofs_no_conversion() {
    let p = verify_typed(MAP).unwrap();
    let a = compile_experimental_own_heap_object(Proof::TypedMap(&p), Route::TypedMap).unwrap();
    et_rel(&a);
    assert_eq!(a.tier(), HeapMapTier::Slots8);
    assert_eq!(a.reference_rows(), p.references().len());
    assert!(matches!(
        a.machine_descriptor().unwrap(),
        OwnO0HeapDescriptor::Map(_)
    ));
    assert!(
        a.check_binding(Proof::TypedMap(&p), Route::TypedMap)
            .is_ok()
    );
    let changed = verify_typed(&MAP.replace("cast::<u8>(41)", "cast::<u8>(43)")).unwrap();
    let b =
        compile_experimental_own_heap_object(Proof::TypedMap(&changed), Route::TypedMap).unwrap();
    assert_ne!(a.bytes(), b.bytes());
    assert!(matches!(
        a.check_binding(Proof::TypedMap(&changed), Route::TypedMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let repeat =
        compile_experimental_own_heap_object(Proof::TypedMap(&p), Route::TypedMap).unwrap();
    assert_eq!(a.bytes(), repeat.bytes());

    let q = verify_set(SET).unwrap();
    let s = compile_experimental_own_heap_object(Proof::TypedSet(&q), Route::TypedSet).unwrap();
    et_rel(&s);
    assert_eq!(s.reference_rows(), q.references().len());
    assert!(matches!(
        s.machine_descriptor().unwrap(),
        OwnO0HeapDescriptor::Set(_)
    ));
    assert!(
        s.check_binding(Proof::TypedSet(&q), Route::TypedSet)
            .is_ok()
    );
    assert!(matches!(
        s.check_binding(Proof::TypedMap(&p), Route::TypedSet),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_heap_object(Proof::TypedSet(&q), Route::TypedMap),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let changed = verify_set(&SET.replace("cast::<i16>(3)", "cast::<i16>(5)")).unwrap();
    let t =
        compile_experimental_own_heap_object(Proof::TypedSet(&changed), Route::TypedSet).unwrap();
    assert_ne!(s.bytes(), t.bytes());
    assert!(matches!(
        s.check_binding(Proof::TypedSet(&changed), Route::TypedSet),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let repeat =
        compile_experimental_own_heap_object(Proof::TypedSet(&q), Route::TypedSet).unwrap();
    assert_eq!(s.bytes(), repeat.bytes());
}

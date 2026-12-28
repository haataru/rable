#![cfg(all(
    feature = "own-o0-effects-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]

// Normal dependency library compiled without cfg(test), unlinked data only.
use rable_codegen::{
    OwnO0Error, OwnO0ScopedObject,
    OwnO0ScopedObjectRoute::{ScopedLoan, ScopedPair},
    OwnO0ScopedProof::{Pair, Single},
    compile_experimental_own_scoped_object,
};
use rable_logic::{
    VerifiedSequenceModule, prepare_scoped_loan_byte_graph, prepare_scoped_loan_machine_layout,
    prepare_scoped_pair_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence;
const SIMPLE: &str = include_str!("../../../examples/closed-typed-sequence/scoped-loan-status.rb");
const PAIRED: &str = include_str!("fixtures/o0_typed_pair.rb");
fn proof(source: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}
fn et_rel(object: &OwnO0ScopedObject<'_>) {
    assert_eq!(&object.bytes()[..4], b"\x7fELF");
    assert_eq!(&object.bytes()[16..18], &1u16.to_le_bytes());
    assert_eq!(&object.bytes()[18..20], &62u16.to_le_bytes());
}
#[test]
fn exact_normal_scoped_single_object_is_bound_to_original_proof() {
    let original = proof(SIMPLE);
    let g = prepare_scoped_loan_byte_graph(&original).unwrap();
    let p = prepare_scoped_loan_machine_layout(&g).unwrap();
    let a = compile_experimental_own_scoped_object(Single(&p), ScopedLoan).unwrap();
    et_rel(&a);
    assert_eq!(a.route(), ScopedLoan);
    assert_eq!(a.entry(), usize::from(p.entry()));
    assert_eq!(a.frame_count(), p.frames().len());
    assert!(a.check_binding(Single(&p), ScopedLoan).is_ok());
    assert!(matches!(
        compile_experimental_own_scoped_object(Single(&p), ScopedPair),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let duplicate = prepare_scoped_loan_machine_layout(&g).unwrap();
    assert!(matches!(
        a.check_binding(Single(&duplicate), ScopedLoan),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let changed = proof(&SIMPLE.replace("-321", "-322").replace("173", "137"));
    let other_graph = prepare_scoped_loan_byte_graph(&changed).unwrap();
    let other = prepare_scoped_loan_machine_layout(&other_graph).unwrap();
    let b = compile_experimental_own_scoped_object(Single(&other), ScopedLoan).unwrap();
    assert_ne!(a.bytes(), b.bytes());
    assert!(b.check_binding(Single(&other), ScopedLoan).is_ok());
    assert!(matches!(
        a.check_binding(Single(&other), ScopedLoan),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let repeat = compile_experimental_own_scoped_object(Single(&p), ScopedLoan).unwrap();
    assert_eq!(a.bytes(), repeat.bytes());
    assert_eq!(a.shapes(), repeat.shapes());
}
#[test]
fn exact_normal_scoped_pair_object_keeps_distinct_route_and_original_proof() {
    let original = proof(PAIRED);
    let g = prepare_scoped_loan_byte_graph(&original).unwrap();
    let p = prepare_scoped_pair_machine_layout(&g).unwrap();
    let a = compile_experimental_own_scoped_object(Pair(&p), ScopedPair).unwrap();
    et_rel(&a);
    assert_eq!(a.route(), ScopedPair);
    assert_eq!(a.entry(), usize::from(p.entry()));
    assert_eq!(a.frame_count(), p.frames().len());
    assert!(a.check_binding(Pair(&p), ScopedPair).is_ok());
    assert!(matches!(
        compile_experimental_own_scoped_object(Pair(&p), ScopedLoan),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        a.check_binding(Pair(&p), ScopedLoan),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let duplicate = prepare_scoped_pair_machine_layout(&g).unwrap();
    assert!(matches!(
        a.check_binding(Pair(&duplicate), ScopedPair),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let changed = proof(&PAIRED.replace("-123", "-124").replace("42", "43"));
    let other_graph = prepare_scoped_loan_byte_graph(&changed).unwrap();
    let other = prepare_scoped_pair_machine_layout(&other_graph).unwrap();
    let b = compile_experimental_own_scoped_object(Pair(&other), ScopedPair).unwrap();
    assert_ne!(a.bytes(), b.bytes());
    assert!(b.check_binding(Pair(&other), ScopedPair).is_ok());
    assert!(matches!(
        a.check_binding(Pair(&other), ScopedPair),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let repeat = compile_experimental_own_scoped_object(Pair(&p), ScopedPair).unwrap();
    assert_eq!(a.bytes(), repeat.bytes());
    assert_eq!(a.shapes(), repeat.shapes());
}

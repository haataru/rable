use rable_logic::{
    ByteSequenceInstruction, TypedMachineLayoutError as E, TypedMachineRole,
    lower_byte_sequence_graph, prepare_native_sequence_layout, prepare_typed_machine_layout,
    verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, LocalKind};

const SAMPLE: &str = include_str!("fixtures/native_sequence_sample.rb");

fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}

#[test]
fn sample_machine_metadata_is_exact_fixed_frame_and_checked_sites() {
    let module = lower(SAMPLE);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    assert!(std::ptr::eq(plan.graph(), &graph));
    assert_eq!(plan.capacity_limit(), 64);
    assert_eq!(plan.max_growth_responses(), 3);
    assert_eq!(plan.schedule().first(), Some(&graph.entry()));
    let main = &module.functions[module.entry];
    assert_eq!(plan.slots().len(), main.locals.len());
    let mut previous_end = 0;
    for (slot, local) in plan.slots().iter().zip(&main.locals) {
        assert_eq!(slot.offset(), previous_end);
        assert_eq!(slot.offset() % 8, 0);
        assert_eq!(slot.reserved_width() % 8, 0);
        let expected = match local.kind {
            LocalKind::Value(shape) => {
                assert_eq!(slot.width(), typed.layout(shape).unwrap().stride() as u32);
                TypedMachineRole::Copy {
                    shape,
                    mutable: local.mutable,
                }
            }
            LocalKind::Owner(owner) => {
                assert_eq!(owner.flavor, ir::OwnerFlavor::Vector);
                assert_eq!(slot.width(), 8);
                TypedMachineRole::Owner {
                    shape: owner.shape,
                    mutable: local.mutable,
                }
            }
            LocalKind::Shared(_) | LocalKind::Exclusive(_) => {
                panic!("fixed Sample profile must never admit a loan role")
            }
        };
        assert_eq!(slot.role(), expected);
        assert_eq!(slot.reserved_width(), (slot.width() + 7) & !7);
        previous_end += slot.reserved_width();
    }
    assert_eq!(plan.frame_bytes(), previous_end);
    assert!(plan.frame_bytes() <= 4096);
    let mut reserves = Vec::new();
    let mut reads = Vec::new();
    for (block, body) in graph.blocks().iter().enumerate() {
        for (op, instruction) in body.instructions.iter().enumerate() {
            match instruction {
                ByteSequenceInstruction::Reserve { .. } => {
                    reserves.push(plan.reserve_byte_target(block, op).unwrap())
                }
                ByteSequenceInstruction::At { .. } => {
                    reads.push(plan.read_byte_range(block, op).unwrap())
                }
                _ => {
                    assert!(plan.reserve_byte_target(block, op).is_none());
                    assert!(plan.read_byte_range(block, op).is_none());
                }
            }
        }
    }
    reserves.sort_unstable();
    reads.sort_by_key(|r| r.start);
    assert_eq!(reserves, [2, 12, 24, 36]);
    assert_eq!(reads, [0..12, 0..12, 12..24]);
    assert!(plan.reserve_byte_target(usize::MAX, 0).is_none());
    assert!(plan.read_byte_range(usize::MAX, 0).is_none());
}

fn rejects(source: &str, check: impl FnOnce(E) -> bool) {
    // The logical source must first be valid: these are extra limitations
    // of the private machine profile, not failures of the existing proof.
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let error = prepare_typed_machine_layout(&graph).unwrap_err();
    assert!(
        check(error.clone()),
        "unexpected preparation error {error:?}"
    );
}

#[test]
fn byte_extent_and_literal_only_fences_include_dead_source_sites() {
    rejects(
        r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u64>=vec_empty::<u64>();let ok:bool=vec_try_reserve(&mut v,9);vec_drop(v);return 42;}
    "#,
        |e| matches!(e, E::OutsideByteProfile(_)),
    );
    rejects(
        r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u64>=vec_empty::<u64>();if false {let ok:bool=vec_try_reserve(&mut v,9);} else {} vec_drop(v);return 42;}
    "#,
        |e| matches!(e, E::OutsideByteProfile(_)),
    );
    rejects(
        r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u8>=vec_empty::<u8>();let n:u64=1;let ok:bool=vec_try_reserve(&mut v,n);vec_drop(v);return 42;}
    "#,
        |e| matches!(e, E::UnsupportedOperand(_)),
    );
    rejects(
        r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u8>=vec_empty::<u8>();let ready:bool=vec_try_reserve(&mut v,1);
        if ready {let ok:bool=vec_try_push(&mut v,7);let i:u64=0;let value:u8=vec_at(&v,i);} else {} vec_drop(v);return 42;}
    "#,
        |e| matches!(e, E::UnsupportedOperand(_)),
    );
}

#[test]
fn fourth_growth_response_and_wide_shape_are_not_prepared() {
    rejects(
        r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u8>=vec_empty::<u8>();let a:bool=vec_try_reserve(&mut v,1);
        let b:bool=vec_try_reserve(&mut v,2);let c:bool=vec_try_reserve(&mut v,3);
        let d:bool=vec_try_reserve(&mut v,4);vec_drop(v);return 42;}
    "#,
        |e| matches!(e, E::IncompleteSchedule(_)),
    );
    rejects(
        r#"
        struct Wide { a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64,i:u64 }
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let v:Vec<Wide>=vec_empty::<Wide>();vec_drop(v);return 42;}
    "#,
        |e| matches!(e, E::UnsupportedShape(_)),
    );
}

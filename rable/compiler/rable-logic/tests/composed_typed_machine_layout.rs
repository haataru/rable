//! The preparation metadata is checked against source roles rather than
//! against a proposed compiled frame. No code generation or native execution.
use rable_logic::{
    ComposedMachineAbi, ComposedMachinePhase, ComposedMachineSite, TypedMachineRole,
    prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, LocalKind, OwnerOrigin, ReturnRelation};
use std::collections::BTreeSet;
const TAKE: &str = include_str!("fixtures/typed_sample_take_return.rb");
const FACTORY: &str = include_str!("fixtures/typed_sample_fresh_take_return.rb");
fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn inspect(
    source: &str,
    expected_frames: usize,
    expected_calls: usize,
    growth: usize,
    activations: usize,
) {
    let source = lower(source);
    let proof = verify_sequence_module(&source).unwrap();
    // Existing native route remains single-frame and must reject this proof.
    assert!(prepare_native_sequence_layout(&proof).is_err());
    let graph = prepare_composed_byte_graph(&proof).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    assert!(std::ptr::eq(plan.graph(), &graph));
    assert_eq!(usize::from(plan.entry()), source.entry);
    assert_eq!(plan.frames().len(), expected_frames);
    assert_eq!(plan.max_activations(), activations);
    assert_eq!(plan.max_depth(), 2);
    assert_eq!(plan.max_growth_responses(), growth);
    assert!(plan.event_bound() >= graph.trace_bound() && plan.event_bound() <= 4096);
    assert_eq!(plan.capacity_limit(), 64);
    assert_eq!(plan.live_owner_limit(), 4);
    let mut markers = BTreeSet::new();
    let mut call_count = 0;
    let mut explicit_sum = 0;
    let mut reserve_targets = BTreeSet::new();
    let mut read_count = 0;
    for (id, (frame, f)) in plan.frames().iter().zip(&source.functions).enumerate() {
        assert_eq!(usize::from(frame.function()), id);
        assert_eq!(frame.slots().len(), f.locals.len());
        let mut next = 0u32;
        for (slot, local) in frame.slots().iter().zip(&f.locals) {
            assert_eq!(slot.offset(), next);
            let (role, width) = match local.kind {
                LocalKind::Shared(_) | LocalKind::Exclusive(_) => {
                    panic!("composed owner transfer fixture must never admit a loan role")
                }
                LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => (
                    TypedMachineRole::Owner {
                        shape: owner.shape,
                        mutable: local.mutable,
                    },
                    8,
                ),
                LocalKind::Owner(_) => {
                    panic!("composed owner transfer fixture must never admit Text")
                }
                LocalKind::Value(shape) => (
                    TypedMachineRole::Copy {
                        shape,
                        mutable: local.mutable,
                    },
                    graph.layout(shape).unwrap().stride() as u32,
                ),
            };
            assert_eq!(slot.role(), role);
            assert_eq!(slot.width(), width);
            assert_eq!(slot.reserved_width(), (width + 7) & !7);
            next += slot.reserved_width();
        }
        assert_eq!(frame.marker_offset(), next);
        assert_eq!(frame.explicit_frame_bytes(), next + 8);
        assert_eq!(graph.frames()[id].frame_bytes, next as usize);
        explicit_sum += frame.explicit_frame_bytes();
        if id == source.entry {
            assert_eq!(frame.abi(), ComposedMachineAbi::EntryU8);
            assert_eq!(frame.unique_return_owner_local(), None);
        } else {
            let ReturnRelation::Owner(rel) = &f.returns else {
                panic!("fixture helper isn't owner-returning")
            };
            let ir::FunctionResult::Owner(owner) = f.result else {
                panic!("fixture helper result")
            };
            assert_eq!(owner.flavor, ir::OwnerFlavor::Vector);
            let shape = owner.shape;
            let expected = match rel.origin {
                OwnerOrigin::Fresh => ComposedMachineAbi::FreshOwner {
                    shape: shape as u16,
                },
                OwnerOrigin::TransferParam(param) => ComposedMachineAbi::TakeReturnOwner {
                    shape: shape as u16,
                    param: param as u16,
                },
            };
            assert_eq!(frame.abi(), expected);
            assert!(frame.unique_return_owner_local().is_some());
        }
        for marker in frame.markers() {
            assert_ne!(marker.value, 0);
            assert!(markers.insert(marker.value));
            assert_eq!(marker.site.function, frame.function());
            assert_eq!(frame.marker(marker.site, marker.phase), Some(marker));
        }
        let entry = ComposedMachineSite {
            function: frame.function(),
            block: f.entry as u16,
            op: None,
        };
        assert!(frame.marker(entry, ComposedMachinePhase::Enter).is_some());
        for (block, b) in f.blocks.iter().enumerate() {
            for (op, instruction) in b.ops.iter().enumerate() {
                let at = ComposedMachineSite {
                    function: frame.function(),
                    block: block as u16,
                    op: Some(op as u16),
                };
                match instruction {
                    ir::Op::Call {
                        callee,
                        args,
                        dest: ir::CallDest::Owner(dest),
                    } => {
                        let actual = frame.call(at).unwrap();
                        assert_eq!(actual.site, at);
                        assert_eq!(actual.abi, plan.frames()[*callee].abi());
                        assert_eq!(usize::from(actual.callee), *callee);
                        assert_eq!(usize::from(actual.dest), *dest);
                        let take = match args.as_slice() {
                            [] => None,
                            [ir::CallArg::Take(local)] => Some(*local as u16),
                            _ => panic!("bad fixture args"),
                        };
                        assert_eq!(actual.take, take);
                        assert_ne!(
                            frame.marker(at, ComposedMachinePhase::Call).unwrap().value,
                            frame
                                .marker(at, ComposedMachinePhase::Resume)
                                .unwrap()
                                .value
                        );
                        assert!(frame.marker(at, ComposedMachinePhase::Local).is_none());
                        call_count += 1;
                    }
                    _ => {
                        assert!(frame.marker(at, ComposedMachinePhase::Local).is_some());
                        assert!(frame.call(at).is_none());
                    }
                }
                if let Some(extent) = frame.reserve_byte_target(at) {
                    reserve_targets.insert(extent);
                }
                if let Some(range) = frame.read_byte_range(at) {
                    assert_eq!(range, 0..4);
                    read_count += 1;
                }
            }
            let at = ComposedMachineSite {
                function: frame.function(),
                block: block as u16,
                op: None,
            };
            match b.exit {
                ir::Exit::ReturnOwner(local) => {
                    assert_eq!(frame.return_owner_local(at), Some(local as u16));
                    assert!(frame.marker(at, ComposedMachinePhase::Return).is_some());
                }
                ir::Exit::Return(_) => {
                    assert!(frame.marker(at, ComposedMachinePhase::Return).is_some())
                }
                _ => assert!(frame.marker(at, ComposedMachinePhase::Return).is_none()),
            }
        }
    }
    assert_eq!(plan.explicit_stack_bound(), explicit_sum);
    assert!(explicit_sum <= 4096);
    assert_eq!(call_count, expected_calls);
    assert_eq!(reserve_targets, BTreeSet::from([4, 8]));
    assert_eq!(read_count, 1);
}
#[test]
fn exact_take_frame_roles_and_phase_sites() {
    inspect(TAKE, 2, 1, 2, 2);
}
#[test]
fn fresh_factory_and_take_use_separate_immutable_frames() {
    inspect(FACTORY, 3, 2, 2, 3);
}
#[test]
fn repeated_helper_calls_bind_distinct_static_sites_and_dynamic_activations() {
    let repeated = TAKE
        .replace(
            "let observed:Sample=vec_at(&expanded,0);",
            "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);",
        )
        .replace("vec_drop(expanded)", "vec_drop(repeated)");
    inspect(&repeated, 2, 2, 3, 3);
}
#[test]
fn unresolved_static_cell_geometry_cannot_be_substituted() {
    let source = lower(TAKE);
    let proof = verify_sequence_module(&source).unwrap();
    let graph = prepare_composed_byte_graph(&proof).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let entry = &plan.frames()[usize::from(plan.entry())];
    let wrong = ComposedMachineSite {
        function: u16::MAX,
        block: 0,
        op: Some(0),
    };
    assert!(entry.call(wrong).is_none());
    assert!(entry.marker(wrong, ComposedMachinePhase::Local).is_none());
    assert!(entry.reserve_byte_target(wrong).is_none());
    assert!(entry.read_byte_range(wrong).is_none());
    assert!(entry.return_owner_local(wrong).is_none());
}

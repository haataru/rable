//! Independent source-backed checks of static mutation role/site obligations.
//! No decoded image, runtime import, process, or native admission is created.
use rable_logic::{
    ByteMutationEvent, ByteMutationExit, ByteSequenceCompletion, ByteSequenceEvent,
    PreparedTypedMutationMachineLayout, TypedMachineRole, TypedMutationCallGuard as G,
    TypedMutationExitKind, TypedMutationExitOperation, TypedMutationMachineSite as S,
    TypedMutationMarkerOutcome as M, TypedMutationPrimitive as P, TypedMutationProfile,
    prepare_byte_pop_graph, prepare_byte_replace_graph, prepare_typed_pop_machine_layout,
    prepare_typed_replace_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence as ir;
use rable_semantics::resource_reference::ReserveResponse as R;
use std::collections::BTreeSet;

const POP: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<u8>=vec_empty::<u8>();
 match vec_try_pop(&mut values){Option::<u8>::Some(unexpected)=>{vec_drop(values);return 99;},Option::<u8>::None=>{},}
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,42);
 if added {} else {vec_drop(values);return 99;}
 match vec_try_pop(&mut values){Option::<u8>::Some(previous)=>{vec_drop(values);return previous;},Option::<u8>::None=>{vec_drop(values);return 99;},}
}
"#;
const REPLACE: &str = r#"
struct Packet { reading:i16, present:bool, code:u8 }
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<Packet>=vec_empty::<Packet>();
 let first:Packet=new Packet{reading:-32768,present:true,code:42};
 let changed:Packet=new Packet{reading:32767,present:false,code:17};
 match vec_try_replace(&mut values,18446744073709551615,changed){
    Option::<Packet>::Some(unexpected)=>{vec_drop(values);return 99;},
    Option::<Packet>::None=>{},
 }
 let ready:bool=vec_try_reserve(&mut values,2);
 if ready {} else {vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,first);
 if added {} else {vec_drop(values);return 99;}
 match vec_try_replace(&mut values,1,first){
    Option::<Packet>::Some(unexpected)=>{vec_drop(values);return 99;},
    Option::<Packet>::None=>{},
 }
 match vec_try_replace(&mut values,0,changed){
    Option::<Packet>::Some(previous)=>{vec_drop(values);return previous.code;},
    Option::<Packet>::None=>{vec_drop(values);return 99;},
 }
}
"#;

fn proof(source: &str) -> rable_logic::VerifiedSequenceModule {
    let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&module).unwrap()
}
fn catalog(plan: &PreparedTypedMutationMachineLayout<'_>) {
    assert_eq!(plan.capacity_limit(), 64);
    assert_eq!(plan.live_owner_limit(), 4);
    assert_eq!(plan.explicit_frame_bytes(), plan.frame_bytes() + 8);
    assert_eq!(plan.marker_offset(), plan.frame_bytes());
    assert!(plan.explicit_frame_bytes() <= 2048);
    let module = plan.verified_module().module();
    assert_eq!(
        plan.slots().len(),
        module.functions[module.entry].locals.len()
    );
    let mut offset = 0;
    for (slot, source) in plan
        .slots()
        .iter()
        .zip(&module.functions[module.entry].locals)
    {
        assert_eq!(slot.offset(), offset);
        assert!(slot.offset().is_multiple_of(8));
        let (role, width) = match source.kind {
            ir::LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => (
                TypedMachineRole::Owner {
                    shape: owner.shape,
                    mutable: source.mutable,
                },
                8,
            ),
            ir::LocalKind::Value(shape) => (
                TypedMachineRole::Copy {
                    shape,
                    mutable: source.mutable,
                },
                plan.layout(shape).unwrap().stride() as u32,
            ),
            ir::LocalKind::Owner(_) | ir::LocalKind::Shared(_) | ir::LocalKind::Exclusive(_) => {
                panic!("mutation fixture must never admit Text or loans")
            }
        };
        assert_eq!(slot.role(), role);
        assert_eq!(slot.width(), width);
        assert_eq!(slot.reserved_width(), width.div_ceil(8) * 8);
        offset += slot.reserved_width();
    }
    assert_eq!(offset, plan.frame_bytes());
    let mut markers = BTreeSet::new();
    let mut sites = BTreeSet::new();
    let mut primitives = BTreeSet::new();
    let mut calls = 0;
    for marker in plan.markers() {
        assert!(marker.value > 0);
        assert!(markers.insert(marker.value));
        assert_eq!(plan.marker(marker.site, marker.outcome), Some(marker));
        if sites.insert(marker.site) {
            for (ordinal, call) in plan.call_sites(marker.site).iter().enumerate() {
                assert_eq!(call.site, marker.site);
                assert_eq!(usize::from(call.ordinal), ordinal);
                primitives.insert(call.primitive);
                calls += 1;
            }
        }
    }
    assert_eq!(plan.required_primitives(), &primitives);
    assert_eq!(plan.tag_bound(), markers.len() + calls);
    assert!(plan.tag_bound() <= 4094);
    let order = plan.schedule();
    assert_eq!(order.first(), Some(&plan.entry()));
    for (i, &block) in order.iter().enumerate() {
        for next in plan.successors(block).unwrap().into_iter().flatten() {
            assert!(order[i + 1..].contains(&next));
        }
    }
}
fn calls(plan: &PreparedTypedMutationMachineLayout<'_>, site: S) -> Vec<(P, Option<u16>, G)> {
    plan.call_sites(site)
        .iter()
        .map(|call| (call.primitive, call.lane, call.guard))
        .collect()
}

#[test]
fn exact_pop_roles_and_some_none_marker_and_call_groups() {
    let proof = proof(POP);
    let graph = prepare_byte_pop_graph(&proof).unwrap();
    let plan = prepare_typed_pop_machine_layout(&graph).unwrap();
    assert!(std::ptr::eq(plan.verified_module(), &proof));
    assert_eq!(plan.profile(), TypedMutationProfile::Pop);
    assert_eq!(plan.max_growth_responses(), 1);
    catalog(&plan);
    assert!(plan.required_primitives().contains(&P::TruncateTail));
    assert!(!plan.required_primitives().contains(&P::Write));
    let mut count = 0;
    for (block, body) in plan.blocks().iter().enumerate() {
        if let ByteMutationExit::TryPop {
            owner,
            dest,
            some_block,
            none_block,
        } = &body.exit
        {
            let (owner, dest, some_block, none_block) = (*owner, *dest, *some_block, *none_block);
            count += 1;
            let exit = plan.mutation_exit(block).unwrap();
            assert_eq!(exit.operation, TypedMutationExitOperation::Pop);
            assert_eq!(exit.stride, 1);
            assert_eq!(usize::from(exit.owner), owner);
            assert_eq!(usize::from(exit.dest), dest);
            assert_eq!(usize::from(exit.some_block), some_block);
            assert_eq!(usize::from(exit.none_block), none_block);
            assert!(matches!(
                plan.slots()[dest].role(),
                TypedMachineRole::Copy { mutable: false, .. }
            ));
            let site = S::Exit {
                block: block as u16,
                kind: TypedMutationExitKind::Pop,
            };
            assert_eq!(exit.site(), site);
            assert!(plan.marker(site, M::Some).is_some());
            assert!(plan.marker(site, M::None).is_some());
            assert!(plan.marker(site, M::Ordinary).is_none());
            assert_eq!(
                calls(&plan, site),
                [
                    (P::Cap, None, G::Always),
                    (P::Len, None, G::Always),
                    (P::Read, Some(0), G::Some),
                    (P::TruncateTail, None, G::Some),
                    (P::Len, None, G::Some),
                    (P::Cap, None, G::Some)
                ]
            );
        }
    }
    assert_eq!(count, 2);
    for mask in 0..8 {
        let schedule = std::array::from_fn::<_, 3, _>(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        });
        let report = plan.evaluate(&schedule);
        assert_eq!(
            report.completion,
            ByteSequenceCompletion::Returned(if schedule[0] == R::Available { 42 } else { 17 })
        );
        assert_eq!(report.responses_consumed, 1);
        assert_eq!(
            report
                .steps
                .iter()
                .filter_map(|s| match &s.event {
                    ByteMutationEvent::TryPop { old, .. } =>
                        Some(old.as_ref().map(|v| v.bytes.clone())),
                    _ => None,
                })
                .collect::<Vec<_>>(),
            if schedule[0] == R::Available {
                vec![None, Some(vec![42])]
            } else {
                vec![None]
            }
        );
    }
}

#[test]
fn exact_replace_geometry_prunes_only_impossible_some_and_retains_lanes() {
    let proof = proof(REPLACE);
    let graph = prepare_byte_replace_graph(&proof).unwrap();
    let plan = prepare_typed_replace_machine_layout(&graph).unwrap();
    assert!(std::ptr::eq(plan.verified_module(), &proof));
    assert_eq!(plan.profile(), TypedMutationProfile::Replace);
    assert_eq!(plan.max_growth_responses(), 1);
    catalog(&plan);
    assert!(plan.required_primitives().contains(&P::Write));
    assert!(!plan.required_primitives().contains(&P::TruncateTail));
    let mut seen = BTreeSet::new();
    for (block, body) in plan.blocks().iter().enumerate() {
        if let ByteMutationExit::TryReplace {
            owner,
            dest,
            some_block,
            none_block,
            ..
        } = &body.exit
        {
            let (owner, dest, some_block, none_block) = (*owner, *dest, *some_block, *none_block);
            let e = plan.mutation_exit(block).unwrap();
            let TypedMutationExitOperation::Replace { index, range } = e.operation else {
                panic!()
            };
            assert!(seen.insert(index));
            assert_eq!(e.stride, 4);
            assert_eq!(usize::from(e.owner), owner);
            assert_eq!(usize::from(e.dest), dest);
            assert_eq!(plan.slots()[dest].width(), 4);
            let site = e.site();
            assert!(plan.marker(site, M::None).is_some());
            if index == u64::MAX {
                assert_eq!(range, None);
                assert!(!e.operation.some_possible());
                assert_eq!(plan.successors(block), Some([None, Some(none_block)]));
                assert!(!plan.schedule().contains(&some_block));
                assert!(plan.marker(site, M::Some).is_none());
                assert_eq!(
                    calls(&plan, site),
                    [(P::Cap, None, G::Always), (P::Len, None, G::Always)]
                );
            } else {
                assert_eq!(range, Some((index * 4, (index + 1) * 4)));
                assert!(e.operation.some_possible());
                assert!(plan.marker(site, M::Some).is_some());
                let mut expected = vec![(P::Cap, None, G::Always), (P::Len, None, G::Always)];
                expected.extend((0..4).map(|lane| (P::Read, Some(lane), G::Some)));
                expected.extend((0..4).map(|lane| (P::Write, Some(lane), G::Some)));
                expected.extend([(P::Len, None, G::Some), (P::Cap, None, G::Some)]);
                assert_eq!(calls(&plan, site), expected);
            }
        }
    }
    assert_eq!(seen, BTreeSet::from([0, 1, u64::MAX]));
    let report = plan.evaluate(&[R::Available]);
    assert_eq!(report.completion, ByteSequenceCompletion::Returned(42));
    assert_eq!(
        report
            .steps
            .iter()
            .filter_map(|s| match &s.event {
                ByteMutationEvent::TryReplace { index, old, .. } =>
                    Some((*index, old.as_ref().map(|v| v.bytes.clone()))),
                _ => None,
            })
            .collect::<Vec<_>>(),
        [(u64::MAX, None), (1, None), (0, Some(vec![0, 128, 1, 42]))]
    );
    assert!(report.steps.iter().any(|s|matches!(&s.event,ByteMutationEvent::Ordinary(ByteSequenceEvent::Drop{retired}) if retired.initialized==[255,127,0,17]&&retired.byte_capacity==8)));
}

#[test]
fn machine_frame_is_stricter_than_abstract_pop_and_profiles_remain_sealed() {
    let fields = (0..8)
        .map(|i| format!("a{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let values = (0..8)
        .map(|i| format!("a{i}:{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let mut source = format!(
        "struct Wide {{{fields}}}\n#[verified] fn main()->u8 effects [Alloc] ensures{{result==42}} {{\n"
    );
    for i in 0..34 {
        source.push_str(&format!("let item{i}:Wide=new Wide{{{values}}};\n"));
    }
    source.push_str("let mut values:Vec<Wide>=vec_empty::<Wide>(); match vec_try_pop(&mut values){Option::<Wide>::Some(unexpected)=>{vec_drop(values);return 99;},Option::<Wide>::None=>{},} vec_drop(values);return 42;}");
    let verified = proof(&source);
    let graph = prepare_byte_pop_graph(&verified).unwrap();
    assert!(prepare_typed_pop_machine_layout(&graph).is_err());
    assert!(prepare_byte_replace_graph(&verified).is_err());
    let replacement = proof(REPLACE);
    assert!(prepare_byte_pop_graph(&replacement).is_err());
}

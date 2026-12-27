//! Independent literal/reference correspondence for actual owner-bearing
//! calls. Neither the prepared encoder nor proof observations are used to
//! manufacture expected bytes or event contents.
use rable_logic::{
    ByteSequenceEvent, ComposedByteCompletion, ComposedByteEvent, ComposedByteOwner,
    ComposedBytePreparationError, ComposedByteReturn, ComposedByteStep, PackedSequenceCopy,
    SequenceByteError, SequenceByteSnapshot, SequenceModuleSite, SequenceSite,
    TypedByteOwnerSnapshot, evaluate_composed_byte_graph, prepare_composed_byte_graph,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, CallDest, Value};
use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleResult, ModuleSite,
    ModuleSnapshot, Snapshot, TypedValue, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
const TAKE: &str = include_str!("fixtures/typed_sample_take_return.rb");
const FACTORY: &str = include_str!("fixtures/typed_sample_fresh_take_return.rb");
fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn site(s: ModuleSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: s.function,
        activation: s.activation,
        site: SequenceSite {
            block: s.block,
            op: s.op,
        },
    }
}
fn bytes(v: &Value) -> Vec<u8> {
    match v {
        Value::Bool(v) => vec![u8::from(*v)],
        Value::U8(v) => vec![*v],
        Value::U64(v) => {
            let mut n = *v;
            (0..8)
                .map(|_| {
                    let b = (n % 256) as u8;
                    n /= 256;
                    b
                })
                .collect()
        }
        Value::I16(v) => {
            let n = i32::from(*v).rem_euclid(65536);
            vec![(n % 256) as u8, (n / 256) as u8]
        }
        Value::Record { name, fields } if name == "Sample" || name == "Peer" => {
            assert!(matches!(
                fields.as_slice(),
                [Value::Bool(_), Value::I16(_), Value::U8(_)]
            ));
            fields.iter().flat_map(bytes).collect()
        }
        other => panic!("unexpected literal fixture value {other:?}"),
    }
}
fn copy(v: &TypedValue) -> PackedSequenceCopy {
    PackedSequenceCopy {
        shape: v.shape,
        bytes: bytes(&v.value),
    }
}
fn snapshot(s: &Snapshot) -> TypedByteOwnerSnapshot {
    assert_eq!(s.flavor, ir::OwnerFlavor::Vector);
    TypedByteOwnerSnapshot {
        local: s.local,
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        byte_capacity: s.capacity * 4,
        initialized: s.initialized.iter().flat_map(bytes).collect(),
    }
}
fn owner(s: &ModuleSnapshot) -> ComposedByteOwner {
    ComposedByteOwner {
        function: s.function,
        activation: s.activation,
        owner: snapshot(&s.owner),
    }
}
fn live(snapshots: &[ModuleSnapshot]) -> Vec<ComposedByteOwner> {
    let mut actual = snapshots.iter().map(owner).collect::<Vec<_>>();
    actual.sort_by_key(|s| (s.activation, s.function, s.owner.local));
    actual
}
fn args(arguments: &[ModuleArgument]) -> Vec<TypedByteOwnerSnapshot> {
    arguments
        .iter()
        .map(|arg| match arg {
            ModuleArgument::Take(s) => snapshot(s),
            _ => panic!("nonowner argument"),
        })
        .collect()
}
fn event(event: &ModuleEvent) -> ComposedByteEvent {
    use ByteSequenceEvent as E;
    match event {
        ModuleEvent::Enter { caller, arguments } => ComposedByteEvent::Enter {
            caller: caller.map(site),
            arguments: args(arguments),
        },
        ModuleEvent::Call {
            callee,
            callee_activation,
            arguments,
            dest: CallDest::Owner(dest),
        } => ComposedByteEvent::Call {
            callee: *callee,
            callee_activation: *callee_activation,
            arguments: args(arguments),
            dest: *dest,
        },
        ModuleEvent::Return {
            caller,
            arguments,
            value,
            relation_holds,
        } => {
            assert!(*relation_holds);
            ComposedByteEvent::Return {
                caller: caller.map(site),
                arguments: args(arguments),
                value: match value {
                    ModuleResult::Copy(v) => ComposedByteReturn::Copy(copy(v)),
                    ModuleResult::Owner(o) => ComposedByteReturn::Owner(snapshot(o)),
                    _ => panic!("nonowner/unit helper return"),
                },
            }
        }
        ModuleEvent::Resume {
            callee_activation,
            dest: CallDest::Owner(dest),
            value: ModuleResult::Owner(s),
        } => ComposedByteEvent::Resume {
            callee_activation: *callee_activation,
            dest: *dest,
            owner: snapshot(s),
        },
        ModuleEvent::Operation(Event::TryPop { owner, dest, old }) => {
            ComposedByteEvent::Mutation(rable_logic::ByteMutationEvent::TryPop {
                owner: *owner,
                dest: *dest,
                old: old.as_ref().map(copy),
            })
        }
        ModuleEvent::Operation(Event::TryReplace {
            owner,
            index,
            value,
            dest,
            old,
        }) => ComposedByteEvent::Mutation(rable_logic::ByteMutationEvent::TryReplace {
            owner: *owner,
            index: *index,
            value: copy(value),
            dest: *dest,
            old: old.as_ref().map(copy),
        }),
        ModuleEvent::Operation(op) => ComposedByteEvent::Operation(match op {
            Event::Copy { dest, value } => E::Copy {
                dest: *dest,
                value: copy(value),
            },
            Event::Project {
                source,
                field,
                dest,
                value,
            } => E::Project {
                source: *source,
                field: *field,
                dest: *dest,
                value: copy(value),
            },
            Event::Empty { owner } => E::Empty { owner: *owner },
            Event::Reserve {
                owner,
                target,
                response,
                success,
            } => E::Reserve {
                owner: *owner,
                target: *target,
                response: *response,
                success: *success,
            },
            Event::Push {
                owner,
                value,
                success,
            } => E::Push {
                owner: *owner,
                value: copy(value),
                success: *success,
            },
            Event::At {
                owner,
                index,
                dest,
                value,
            } => E::At {
                owner: *owner,
                index: *index,
                dest: *dest,
                value: copy(value),
            },
            Event::Len {
                owner,
                dest,
                length,
            } => E::Len {
                owner: *owner,
                dest: *dest,
                length: *length,
            },
            Event::Move { source, dest, id } => E::Move {
                source: *source,
                dest: *dest,
                identity: id.generation(),
            },
            Event::Drop { retired } => {
                let typed = snapshot(retired);
                E::Drop {
                    retired: SequenceByteSnapshot {
                        local: typed.local,
                        identity: typed.identity,
                        shape: typed.shape,
                        byte_capacity: typed.byte_capacity,
                        initialized: typed.initialized,
                    },
                }
            }
            _ => panic!("unsupported literal fixture operation {op:?}"),
        }),
        _ => panic!("unsupported literal fixture event {event:?}"),
    }
}
fn compare(source: &str, expect_growth: usize, factory: bool) {
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_native_sequence_layout(&proof).is_err());
    let graph = prepare_composed_byte_graph(&proof).unwrap();
    assert_eq!(graph.entry(), module.entry);
    assert_eq!(graph.max_growth_responses(), expect_growth);
    let mut schedules = Vec::new();
    for mask in 0..(1usize << expect_growth) {
        schedules.push(
            (0..expect_growth)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>(),
        );
    }
    schedules.push(vec![R::Denied]);
    schedules.push(vec![]);
    schedules.push(vec![R::Available]);
    for schedule in schedules {
        let reference = run_module(&module, &schedule, ir::MAX_WORK as u64).unwrap();
        let actual = evaluate_composed_byte_graph(&graph, &schedule);
        assert_eq!(actual.responses_consumed, reference.reserves_consumed);
        assert_eq!(
            actual.unused_responses,
            schedule.len() - reference.reserves_consumed
        );
        let expected = reference
            .steps
            .iter()
            .map(|step| ComposedByteStep {
                site: site(step.site),
                event: event(&step.event),
                live: live(&step.live),
            })
            .collect::<Vec<_>>();
        assert_eq!(actual.steps, expected, "schedule {schedule:?}");
        assert_eq!(actual.live, live(&reference.live));
        match reference.completion {
            ModuleCompletion::Returned(Some(Value::U8(value))) => {
                assert_eq!(actual.completion, ComposedByteCompletion::Returned(value));
                assert_eq!(value, if schedule[0] == R::Denied { 17 } else { 173 });
                assert!(actual.live.is_empty());
                let retired = actual
                    .steps
                    .iter()
                    .filter_map(|s| match &s.event {
                        ComposedByteEvent::Operation(ByteSequenceEvent::Drop { retired }) => {
                            Some(retired)
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(retired.len(), if factory { 2 } else { 1 });
                assert_eq!(retired[0].identity, u64::from(factory));
                assert_eq!(
                    retired[0].initialized,
                    if value == 17 {
                        vec![]
                    } else {
                        vec![1, 0, 128, 173]
                    }
                );
                if value == 17 {
                    assert_eq!(retired[0].byte_capacity, 0);
                } else if expect_growth == 2 {
                    assert_eq!(
                        retired[0].byte_capacity,
                        if schedule[1] == R::Available { 8 } else { 4 }
                    );
                }
                if factory {
                    assert_eq!(retired[1].identity, 0);
                    assert!(retired[1].initialized.is_empty());
                }
            }
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => assert!(matches!(
                actual.completion,
                ComposedByteCompletion::Stopped {
                    error: SequenceByteError::MissingResponse,
                    ..
                }
            )),
            other => panic!("unexpected source completion {other:?}"),
        }
    }
    let excess = evaluate_composed_byte_graph(&graph, &vec![R::Available; expect_growth + 1]);
    assert!(matches!(
        excess.completion,
        ComposedByteCompletion::Stopped {
            error: SequenceByteError::OutsideProfile,
            ..
        }
    ));
    assert!(excess.steps.is_empty());
}
#[test]
fn actual_take_return_byte_trace_matches_independent_reference_all_histories() {
    compare(TAKE, 2, false);
}
#[test]
fn actual_fresh_take_return_retains_suspended_peer_all_histories() {
    compare(FACTORY, 2, true);
}
#[test]
fn repeated_helper_calls_keep_distinct_activation_and_global_response_budget() {
    let repeated = TAKE
        .replace(
            "let observed:Sample=vec_at(&expanded,0);",
            "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);",
        )
        .replace("vec_drop(expanded)", "vec_drop(repeated)");
    compare(&repeated, 3, false);
    let module = lower(&repeated);
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_byte_graph(&proof).unwrap();
    let actual = evaluate_composed_byte_graph(&graph, &[R::Available, R::Denied, R::Available]);
    let calls = actual
        .steps
        .iter()
        .filter_map(|step| match &step.event {
            ComposedByteEvent::Call {
                callee_activation,
                arguments,
                ..
            } => Some((*callee_activation, arguments[0].identity)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls, [(1, 0), (2, 0)]);
    let over = repeated
        .replace(
            "let observed:Sample=vec_at(&repeated,0);",
            "let too_many:Vec<Sample>=expand(repeated);let observed:Sample=vec_at(&too_many,0);",
        )
        .replace("vec_drop(repeated)", "vec_drop(too_many)");
    let module = lower(&over);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(matches!(
        prepare_composed_byte_graph(&proof),
        Err(ComposedBytePreparationError::History {
            error: SequenceByteError::MissingResponse,
            ..
        })
    ));
}
#[test]
fn broader_verified_helper_shapes_and_dynamic_reserve_remain_outside_private_model() {
    let dynamic = TAKE.replace(
        "let grown:bool=vec_try_reserve(&mut buffer,2);",
        "let target:u64=2;let grown:bool=vec_try_reserve(&mut buffer,target);",
    );
    let module = lower(&dynamic);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(matches!(
        prepare_composed_byte_graph(&proof),
        Err(ComposedBytePreparationError::UnsupportedSite(_))
    ));
    let scalar = r#"#[verified] fn identity(value:u8)->u8 ensures{result==value}{return value;}
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}{let v:Vec<i16>=vec_empty::<i16>();let answer:u8=identity(42);vec_drop(v);return answer;}"#;
    let module = lower(scalar);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(matches!(
        prepare_composed_byte_graph(&proof),
        Err(ComposedBytePreparationError::UnsupportedFrame(_)
            | ComposedBytePreparationError::UnsupportedSite(_))
    ));
}

// Loan proof supports a call-scoped formal but neither of the previous native
// byte profiles has a representation for that role. Do not silently downgrade
// it to an ordinary owner or treat the unsupported graph as a one-frame one.
#[test]
fn scoped_loan_proof_does_not_admit_either_native_byte_profile() {
    let source = r#"
        #[verified] fn inspect(v:&Vec<i16>)->u8 effects [Alloc]
        ensures{result==42}
        {let n:u64=vec_len(v);return 42;}
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {
          let values:Vec<i16>=vec_empty::<i16>();
          let answer:u8=inspect(&values);
          vec_drop(values);return answer;
        }
    "#;
    let module = lower(source);
    let proof = verify_sequence_module(&module).expect("closed loan proof");
    assert!(rable_logic::prepare_byte_replace_graph(&proof).is_err());
    assert!(rable_logic::prepare_byte_pop_graph(&proof).is_err());
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(matches!(
        prepare_composed_byte_graph(&proof),
        Err(ComposedBytePreparationError::UnsupportedFrame(_)
            | ComposedBytePreparationError::UnsupportedSite(_))
    ));
}

#[test]
fn text_conversion_and_dormant_text_roles_remain_outside_composed_raw_vectors() {
    let source = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let bytes:Vec<u8>=vec_empty::<u8>();
 match string_try_from_utf8(bytes) {
  Result::<String, Vec<u8>>::Ok(text)=>{let returned:String=keep(text);let restored:Vec<u8>=string_into_bytes(returned);vec_drop(restored);return 42;},
  Result::<String, Vec<u8>>::Err(raw)=>{vec_drop(raw);return 99;},
 }
}
"#;
    let proof = verify_sequence_module(&lower(source)).unwrap();
    assert!(matches!(
        prepare_composed_byte_graph(&proof),
        Err(ComposedBytePreparationError::UnsupportedFrame(_)
            | ComposedBytePreparationError::UnsupportedSite(_))
    ));
    // All stored functions are checked, not just executed roles. A text slot
    // that never becomes initialized cannot impersonate raw Vec<u8>.
    let mut module = lower(TAKE);
    let byte = module
        .shapes
        .iter()
        .position(|ty| *ty == rable_mir::Ty::U8)
        .unwrap();
    let helper = module
        .functions
        .iter()
        .position(|f| f.name != "main")
        .unwrap();
    module.functions[helper].locals.push(ir::LocalDecl {
        kind: ir::LocalKind::Owner(ir::OwnerType::text(byte)),
        mutable: false,
    });
    let proof = verify_sequence_module(&module).unwrap();
    assert!(
        matches!(prepare_composed_byte_graph(&proof),Err(ComposedBytePreparationError::UnsupportedFrame(f)) if f==helper)
    );
}

const MUTATION: &str = include_str!("fixtures/composed_mixed_mutation.rb");

#[test]
fn composed_mixed_mutation_exact_owner_identity_and_old_payloads_all_histories() {
    use rable_logic::{
        ByteMutationEvent as M, evaluate_composed_mutation_graph, prepare_composed_mutation_graph,
        prepare_composed_text_graph,
    };
    let module = lower(MUTATION);
    let proof = verify_sequence_module(&module).unwrap();
    // Existing native-preparation graph types remain strictly unavailable.
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
    assert!(prepare_composed_text_graph(&proof).is_err());
    assert!(
        prepare_composed_mutation_graph(&verify_sequence_module(&lower(TAKE)).unwrap()).is_err()
    );
    let graph = prepare_composed_mutation_graph(&proof).unwrap();
    assert_eq!(graph.max_growth_responses(), 3);
    let mut completed = 0;
    let mut incomplete = 0;
    for k in 0..=3 {
        for mask in 0..(1usize << k) {
            let schedule = (0..k)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let source = run_module(&module, &schedule, ir::MAX_WORK as u64).unwrap();
            let modeled = evaluate_composed_mutation_graph(&graph, &schedule);
            let steps = source
                .steps
                .iter()
                .map(|step| ComposedByteStep {
                    site: site(step.site),
                    event: event(&step.event),
                    live: live(&step.live),
                })
                .collect::<Vec<_>>();
            assert_eq!(modeled.steps, steps, "{schedule:?}");
            assert_eq!(modeled.live, live(&source.live));
            assert_eq!(modeled.responses_consumed, source.reserves_consumed);
            assert_eq!(modeled.unused_responses, k - source.reserves_consumed);
            match source.completion {
                ModuleCompletion::Returned(Some(Value::U8(value))) => {
                    let expected = if schedule[0] == R::Denied {
                        17
                    } else if schedule[1] == R::Denied {
                        19
                    } else {
                        41
                    };
                    assert_eq!(value, expected);
                    assert_eq!(
                        modeled.completion,
                        ComposedByteCompletion::Returned(expected)
                    );
                    if k < 3 {
                        completed += 1;
                    }
                    if expected == 41 {
                        let kinds = modeled
                            .steps
                            .iter()
                            .filter_map(|s| match &s.event {
                                ComposedByteEvent::Mutation(M::TryReplace { old, .. }) => {
                                    Some((s.site.activation, true, old.clone()))
                                }
                                ComposedByteEvent::Mutation(M::TryPop { old, .. }) => {
                                    Some((s.site.activation, false, old.clone()))
                                }
                                _ => None,
                            })
                            .collect::<Vec<_>>();
                        assert_eq!(kinds.len(), 3);
                        assert_eq!((kinds[0].0, kinds[0].1, &kinds[0].2), (1, true, &None));
                        assert_eq!(kinds[1].0, 1);
                        let previous = kinds[1].2.as_ref().unwrap();
                        let popped = kinds[2].2.as_ref().unwrap();
                        assert!(kinds[1].1 && !kinds[2].1 && kinds[2].0 == 0);
                        assert_eq!(previous.shape, popped.shape);
                        assert_eq!(previous.bytes, [1, 0, 128, 173]);
                        assert_eq!(popped.bytes, [0, 255, 127, 41]);
                        let call = modeled
                            .steps
                            .iter()
                            .find(|s| matches!(s.event, ComposedByteEvent::Call { .. }))
                            .unwrap();
                        let ComposedByteEvent::Call { arguments, .. } = &call.event else {
                            unreachable!()
                        };
                        let resumed = modeled
                            .steps
                            .iter()
                            .find(|s| matches!(s.event, ComposedByteEvent::Resume { .. }))
                            .unwrap();
                        let ComposedByteEvent::Resume {
                            owner: returned, ..
                        } = &resumed.event
                        else {
                            unreachable!()
                        };
                        assert_eq!(returned.identity, arguments[0].identity);
                        assert_eq!(returned.shape, arguments[0].shape);
                        let peer = call
                            .live
                            .iter()
                            .find(|o| o.owner.identity != returned.identity)
                            .unwrap();
                        assert_ne!(peer.owner.shape, returned.shape);
                        assert_eq!(peer.owner.initialized, [1, 0, 128, 42]);
                        assert!(resumed.live.contains(peer));
                        assert_eq!(returned.initialized, [0, 255, 127, 41]);
                    }
                }
                ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                    assert!(k < 3);
                    incomplete += 1;
                    let ComposedByteCompletion::Stopped {
                        site,
                        error: SequenceByteError::MissingResponse,
                    } = modeled.completion
                    else {
                        panic!("wrong model stop");
                    };
                    let at = site
                        .site
                        .op
                        .expect("missing response only at a stored operation");
                    assert!(matches!(
                        module.functions[site.function].blocks[site.site.block].ops[at],
                        ir::Op::ReserveTo { .. }
                    ));
                }
                other => panic!("unexpected source completion {other:?}"),
            }
        }
    }
    assert_eq!((completed, incomplete), (4, 3));
    let bad = evaluate_composed_mutation_graph(&graph, &[R::Available; 4]);
    assert!(matches!(
        bad.completion,
        ComposedByteCompletion::Stopped {
            error: SequenceByteError::OutsideProfile,
            ..
        }
    ));
    assert!(bad.steps.is_empty());
}

#[test]
fn composed_mixed_mutation_rejects_wrong_nominal_moved_owner_and_unsupported_stored_sites() {
    use rable_logic::prepare_composed_mutation_graph;
    let wrong_nominal = MUTATION.replace("let next:Sample=new Sample", "let next:Peer=new Peer");
    let moved_owner = MUTATION.replace("vec_try_pop(&mut returned)", "vec_try_pop(&mut samples)");
    for source in [wrong_nominal, moved_owner] {
        assert_ne!(source, MUTATION);
        let ast = rable_syntax::parse(&source).unwrap();
        if let Ok(module) = ir::lower_module(&ast) {
            assert!(verify_sequence_module(&module).is_err());
        }
    }
    let false_relation = MUTATION.replace(
        "proof_prefix(result)==[new Sample{valid:false,reading:32767,code:41}]",
        "proof_prefix(result)==[new Sample{valid:false,reading:32767,code:40}]",
    );
    assert_ne!(false_relation, MUTATION);
    assert!(verify_sequence_module(&lower(&false_relation)).is_err());

    // Proof-supported forms intentionally outside this mathematical machine
    // profile: a local rather than literal replacement index and a dormant
    // oversized reserve. Both must fail at preparation, before evaluation.
    let dynamic_index = MUTATION.replace(
        "match vec_try_replace(&mut buffer,0,next)",
        "let position:u64=0;match vec_try_replace(&mut buffer,position,next)",
    );
    let dormant = MUTATION.replace(
        "let grown:bool=vec_try_reserve(&mut buffer,2);",
        "let dormant:bool=false;if dormant {let huge:bool=vec_try_reserve(&mut buffer,17);}else{}let grown:bool=vec_try_reserve(&mut buffer,2);",
    );
    for source in [dynamic_index, dormant] {
        assert_ne!(source, MUTATION);
        let proof = verify_sequence_module(&lower(&source)).unwrap();
        assert!(prepare_composed_mutation_graph(&proof).is_err());
    }
}

#[test]
fn composed_mutation_machine_metadata_has_unique_frame_tags_and_exact_lane_groups() {
    use rable_logic::{
        TypedMutationCallGuard as G, TypedMutationExitOperation as O, TypedMutationPrimitive as P,
        prepare_composed_mutation_graph, prepare_composed_mutation_machine_layout,
    };
    let checked = verify_sequence_module(&lower(MUTATION)).unwrap();
    let graph = prepare_composed_mutation_graph(&checked).unwrap();
    let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), 3);
    assert_eq!(plan.max_depth(), 2);
    assert_eq!(plan.frames().len(), 2);
    assert!(plan.explicit_stack_bound() <= 4096 && plan.event_bound() <= 4096);
    let mut tags = std::collections::BTreeSet::new();
    let mut sites = 0;
    for frame in plan.frames() {
        for marker in frame.markers() {
            assert!(tags.insert(marker.value));
        }
        for m in frame.mutations() {
            sites += 1;
            assert_eq!(m.site.function, frame.function());
            assert!(m.site.op.is_none());
            assert_eq!(m.exit.stride, 4);
            assert!(tags.insert(m.none_marker));
            let group = m
                .calls
                .iter()
                .map(|x| (x.primitive, x.lane, x.guard))
                .collect::<Vec<_>>();
            assert_eq!(
                &group[..2],
                &[(P::Cap, None, G::Always), (P::Len, None, G::Always)]
            );
            assert_eq!(
                m.calls.iter().map(|c| c.ordinal).collect::<Vec<_>>(),
                (0..group.len() as u16).collect::<Vec<_>>()
            );
            match m.exit.operation {
                O::Replace {
                    index: u64::MAX,
                    range: None,
                } => assert_eq!(group.len(), 2),
                O::Replace {
                    index: 0,
                    range: Some((0, 4)),
                } => {
                    assert!(tags.insert(m.some_marker.unwrap()));
                    assert_eq!(
                        &group[2..6],
                        &[
                            (P::Read, Some(0), G::Some),
                            (P::Read, Some(1), G::Some),
                            (P::Read, Some(2), G::Some),
                            (P::Read, Some(3), G::Some)
                        ]
                    );
                    assert_eq!(
                        &group[6..10],
                        &[
                            (P::Write, Some(0), G::Some),
                            (P::Write, Some(1), G::Some),
                            (P::Write, Some(2), G::Some),
                            (P::Write, Some(3), G::Some)
                        ]
                    );
                    assert_eq!(
                        &group[10..],
                        &[(P::Len, None, G::Some), (P::Cap, None, G::Some)]
                    );
                }
                O::Pop => {
                    assert!(tags.insert(m.some_marker.unwrap()));
                    assert_eq!(group[6], (P::TruncateTail, None, G::Some));
                    assert_eq!(
                        &group[7..],
                        &[(P::Len, None, G::Some), (P::Cap, None, G::Some)]
                    );
                }
                other => panic!("unexpected exact mutation exit: {other:?}"),
            }
            if matches!(m.exit.operation, O::Replace { range: None, .. }) {
                assert!(m.some_marker.is_none());
            }
        }
    }
    assert_eq!(sites, 3);
}

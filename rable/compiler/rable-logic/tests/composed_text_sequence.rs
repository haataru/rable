//! Independent source-to-byte correspondence for the sealed text model.
use rable_logic::{
    ByteSequenceEvent as B, ComposedByteCompletion, ComposedByteEvent as E, ComposedByteOwner,
    ComposedByteReturn, ComposedByteStep, PackedSequenceCopy, SequenceByteError,
    SequenceByteSnapshot, SequenceModuleSite, SequenceSite, TextConversionKind as K,
    TypedByteOwnerSnapshot, evaluate_composed_text_graph, prepare_composed_byte_graph,
    prepare_composed_text_graph, prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, CallDest, OwnerFlavor, Value};
use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleResult, ModuleSite,
    ModuleSnapshot, Snapshot, TextConversionKind, TypedValue, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
const SOURCE: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,4);
 if ready {} else {vec_drop(peer);vec_drop(bytes);return 20;}
 let p:bool=vec_try_reserve(&mut peer,1);
 if p {} else {vec_drop(peer);vec_drop(bytes);return 21;}
 let pushed:bool=vec_try_push(&mut peer,65535);
 if pushed {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 let first:bool=vec_try_push(&mut bytes,226);
 let second:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(text)=>{string_drop(text);vec_drop(peer);return 99;},
  Result::<String,Vec<u8>>::Err(raw)=>{
   let mut recovered:Vec<u8>=raw;
   let third:bool=vec_try_push(&mut recovered,172);
   match string_try_from_utf8(recovered) {
    Result::<String,Vec<u8>>::Ok(text)=>{
     let moved:String=text;
     let output:String=keep(moved);
     let n:u64=string_byte_len(&output);
     let selected:u8=string_byte_at(&output,2);
     let restored:Vec<u8>=string_into_bytes(output);
     let saved:u8=vec_at(&restored,0);
     vec_drop(restored);vec_drop(peer);return 42;
    },
    Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 43;},
   }
  },
 }
}
"#;
// Exact independent encoding of the fixture's four scalar types, never the
// prepared graph's byte layout or the proof's event rows.
fn bytes(v: &Value) -> Vec<u8> {
    match v {
        Value::U8(v) => vec![*v],
        Value::U16(v) => v.to_le_bytes().to_vec(),
        Value::U64(v) => v.to_le_bytes().to_vec(),
        Value::Bool(v) => vec![u8::from(*v)],
        _ => panic!("fixture scalar"),
    }
}
fn copy(v: &TypedValue) -> PackedSequenceCopy {
    PackedSequenceCopy {
        shape: v.shape,
        bytes: bytes(&v.value),
    }
}
fn snapshot(m: &ir::SequenceModule, s: &Snapshot) -> TypedByteOwnerSnapshot {
    let width = match m.shapes[s.shape] {
        Ty::U8 => 1,
        Ty::U16 => 2,
        _ => panic!("fixture owner shape"),
    };
    TypedByteOwnerSnapshot {
        local: s.local,
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        byte_capacity: s.capacity * width,
        initialized: s.initialized.iter().flat_map(bytes).collect(),
    }
}
fn live(m: &ir::SequenceModule, s: &[ModuleSnapshot]) -> Vec<ComposedByteOwner> {
    let mut a = s
        .iter()
        .map(|s| ComposedByteOwner {
            function: s.function,
            activation: s.activation,
            owner: snapshot(m, &s.owner),
        })
        .collect::<Vec<_>>();
    a.sort_by_key(|s| (s.activation, s.function, s.owner.local));
    a
}
fn args(m: &ir::SequenceModule, a: &[ModuleArgument]) -> Vec<TypedByteOwnerSnapshot> {
    a.iter()
        .map(|a| match a {
            ModuleArgument::Take(s) => snapshot(m, s),
            _ => panic!("only owner arguments"),
        })
        .collect()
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
fn event(m: &ir::SequenceModule, e: &ModuleEvent) -> E {
    match e {
        ModuleEvent::Enter { caller, arguments } => E::Enter {
            caller: caller.map(site),
            arguments: args(m, arguments),
        },
        ModuleEvent::Call {
            callee,
            callee_activation,
            arguments,
            dest: CallDest::Owner(dest),
        } => E::Call {
            callee: *callee,
            callee_activation: *callee_activation,
            arguments: args(m, arguments),
            dest: *dest,
        },
        ModuleEvent::Return {
            caller,
            arguments,
            value,
            relation_holds,
        } => {
            assert!(*relation_holds);
            E::Return {
                caller: caller.map(site),
                arguments: args(m, arguments),
                value: match value {
                    ModuleResult::Copy(v) => ComposedByteReturn::Copy(copy(v)),
                    ModuleResult::Owner(o) => ComposedByteReturn::Owner(snapshot(m, o)),
                    _ => panic!("unsupported unit"),
                },
            }
        }
        ModuleEvent::Resume {
            callee_activation,
            dest: CallDest::Owner(dest),
            value: ModuleResult::Owner(s),
        } => E::Resume {
            callee_activation: *callee_activation,
            dest: *dest,
            owner: snapshot(m, s),
        },
        ModuleEvent::Operation(e) => match e {
            Event::Copy { dest, value } => E::Operation(B::Copy {
                dest: *dest,
                value: copy(value),
            }),
            Event::Empty { owner } => E::Operation(B::Empty { owner: *owner }),
            Event::Reserve {
                owner,
                target,
                response,
                success,
            } => E::Operation(B::Reserve {
                owner: *owner,
                target: *target,
                response: *response,
                success: *success,
            }),
            Event::Push {
                owner,
                value,
                success,
            } => E::Operation(B::Push {
                owner: *owner,
                value: copy(value),
                success: *success,
            }),
            Event::At {
                owner,
                index,
                dest,
                value,
            } => E::Operation(B::At {
                owner: *owner,
                index: *index,
                dest: *dest,
                value: copy(value),
            }),
            Event::Len {
                owner,
                dest,
                length,
            } => E::Operation(B::Len {
                owner: *owner,
                dest: *dest,
                length: *length,
            }),
            Event::TextAt {
                owner,
                index,
                dest,
                value,
            } => E::TextAt {
                owner: *owner,
                index: *index,
                dest: *dest,
                value: copy(value),
            },
            Event::TextAppend {
                dst,
                src,
                before,
                source,
                after,
                response,
                success,
            } => E::TextAppend {
                dst: *dst,
                src: *src,
                before: snapshot(m, before),
                source: snapshot(m, source),
                after: snapshot(m, after),
                response: *response,
                success: *success,
            },
            Event::TextLen {
                owner,
                dest,
                length,
            } => E::TextLen {
                owner: *owner,
                dest: *dest,
                length: *length,
            },
            Event::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            } => E::TextConversion {
                source: *source,
                before: snapshot(m, before),
                dest: *dest,
                after: snapshot(m, after),
                kind: match kind {
                    TextConversionKind::IntoBytes => K::IntoBytes,
                    TextConversionKind::Utf8Ok => K::Utf8Ok,
                    TextConversionKind::Utf8Err => K::Utf8Err,
                },
            },
            Event::Move { source, dest, id } => E::Operation(B::Move {
                source: *source,
                dest: *dest,
                identity: id.generation(),
            }),
            Event::Drop { retired } => {
                let s = snapshot(m, retired);
                if s.flavor == OwnerFlavor::Utf8Text {
                    E::TextDrop { retired: s }
                } else {
                    E::Operation(B::Drop {
                        retired: SequenceByteSnapshot {
                            local: s.local,
                            identity: s.identity,
                            shape: s.shape,
                            byte_capacity: s.byte_capacity,
                            initialized: s.initialized,
                        },
                    })
                }
            }
            other => panic!("unsupported fixture operation {other:?}"),
        },
        other => panic!("unsupported fixture event {other:?}"),
    }
}
fn lower(s: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(s).unwrap()).unwrap()
}
fn compare(source: &str, final_status: u8, expected_conversions: &[K], expected_prefix: &[u8]) {
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let growth = graph.max_growth_responses();
    for length in 0..=growth {
        for mask in 0..(1usize << length) {
            let schedule = (0..length)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let reference = run_module(&module, &schedule, ir::MAX_WORK as u64).unwrap();
            let actual = evaluate_composed_text_graph(&graph, &schedule);
            assert_eq!(actual.responses_consumed, reference.reserves_consumed);
            assert_eq!(
                actual.unused_responses,
                schedule.len() - reference.reserves_consumed
            );
            let expected = reference
                .steps
                .iter()
                .map(|s| ComposedByteStep {
                    site: site(s.site),
                    event: event(&module, &s.event),
                    live: live(&module, &s.live),
                })
                .collect::<Vec<_>>();
            assert_eq!(actual.steps, expected, "schedule {schedule:?}");
            assert_eq!(actual.live, live(&module, &reference.live));
            match reference.completion {
                ModuleCompletion::Returned(Some(Value::U8(code))) => {
                    assert_eq!(actual.completion, ComposedByteCompletion::Returned(code));
                    assert!(actual.live.is_empty());
                    let conversions = actual
                        .steps
                        .iter()
                        .filter_map(|s| match &s.event {
                            E::TextConversion {
                                before,
                                after,
                                kind,
                                ..
                            } => Some((s, before, after, kind)),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    if schedule.iter().all(|r| *r == R::Available) && length == growth {
                        assert_eq!(code, final_status);
                        assert_eq!(
                            conversions
                                .iter()
                                .map(|(_, _, _, k)| **k)
                                .collect::<Vec<_>>(),
                            expected_conversions
                        );
                        assert!(
                            conversions
                                .iter()
                                .all(|(_, a, b, _)| a.identity == b.identity
                                    && a.byte_capacity == b.byte_capacity
                                    && a.initialized == b.initialized)
                        );
                        assert_eq!(conversions.last().unwrap().2.initialized, expected_prefix);
                    } else if code == 20 || code == 21 {
                        assert!(conversions.is_empty());
                    }
                }
                ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                    assert!(matches!(
                        actual.completion,
                        ComposedByteCompletion::Stopped {
                            error: SequenceByteError::MissingResponse,
                            ..
                        }
                    ))
                }
                other => panic!("unexpected fixture outcome {other:?}"),
            }
        }
    }
}
#[test]
fn invalid_truncated_bytes_recover_then_retag_same_owner_through_helper() {
    compare(
        SOURCE,
        42,
        &[K::Utf8Err, K::Utf8Ok, K::IntoBytes],
        &[226, 130, 172],
    );
    compare(
        &SOURCE.replace(
            "vec_try_push(&mut recovered,172)",
            "vec_try_push(&mut recovered,127)",
        ),
        43,
        &[K::Utf8Err, K::Utf8Err],
        &[226, 130, 127],
    );
}
fn single(bytes: &[u8], cap: usize) -> String {
    let pushes = bytes
        .iter()
        .enumerate()
        .map(|(i, b)| format!("let p{i}:bool=vec_try_push(&mut v,{b});"))
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        r#"#[verified] fn main()->u8 effects [Alloc] ensures{{result==20 || result==42 || result==43}} {{
 let mut v:Vec<u8>=vec_empty::<u8>();let ready:bool=vec_try_reserve(&mut v,{cap});if ready {{}} else {{vec_drop(v);return 20;}}
 {pushes}
 match string_try_from_utf8(v){{
 Result::<String,Vec<u8>>::Ok(t)=>{{let n:u64=string_byte_len(&t);string_drop(t);return 42;}},
 Result::<String,Vec<u8>>::Err(raw)=>{{vec_drop(raw);return 43;}},
 }}
 }}"#
    )
}
#[test]
fn empty_and_utf8_scalar_boundaries_and_full_64_bytes_are_exact() {
    for (bytes, valid) in [
        (&[][..], true),
        (&[0, 127][..], true),
        (&[194, 128][..], true),
        (&[244, 143, 191, 191][..], true),
        (&[192, 128][..], false),
        (&[237, 160, 128][..], false),
        (&[244, 144, 128, 128][..], false),
        (&[128][..], false),
    ] {
        compare(
            &single(bytes, 4),
            if valid { 42 } else { 43 },
            &[if valid { K::Utf8Ok } else { K::Utf8Err }],
            bytes,
        );
    }
    let full = [0x61; 64];
    compare(&single(&full, 64), 42, &[K::Utf8Ok], &full);
}
#[test]
fn text_profile_cannot_widen_old_vector_or_native_profiles() {
    let m = lower(include_str!("fixtures/typed_sample_take_return.rb"));
    let p = verify_sequence_module(&m).unwrap();
    assert!(prepare_composed_byte_graph(&p).is_ok());
    assert!(prepare_composed_text_graph(&p).is_err());
}

#[test]
fn composed_append_matches_reference_and_proof_all_histories_but_native_denied() {
    let source = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let first:bool=vec_try_reserve(&mut a,2);
 if first{}else{vec_drop(a);vec_drop(b);return 20;}
 let second:bool=vec_try_reserve(&mut b,3);
 if second{}else{vec_drop(a);vec_drop(b);return 21;}
 let a0:bool=vec_try_push(&mut a,194);let a1:bool=vec_try_push(&mut a,128);
 let b0:bool=vec_try_push(&mut b,226);let b1:bool=vec_try_push(&mut b,130);let b2:bool=vec_try_push(&mut b,172);
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{
   let mut dst:String=t;
   match string_try_from_utf8(b) {
   Result::<String,Vec<u8>>::Ok(src)=>{
     let appended:bool=string_try_append(&mut dst,&src);
     if appended {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,4);string_drop(dst);string_drop(src);return 42;}
     else {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,1);string_drop(dst);string_drop(src);return 22;}
   },
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);return 99;},
   }
 },
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);return 99;},
 }
}
"#;
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_composed_byte_graph(&proof).is_err());
    assert!(prepare_native_sequence_layout(&proof).is_err());
    let graph = prepare_composed_text_graph(&proof).unwrap();
    assert_eq!(graph.max_growth_responses(), 3);
    assert!(rable_logic::prepare_composed_text_machine_layout(&graph).is_err());
    let append_sites = rable_logic::prepare_composed_text_append_sites(&graph).unwrap();
    assert_eq!(
        append_sites.coverage(),
        rable_logic::TextAppendMachineCoverage {
            full: 8,
            short_complete: 4,
            short_incomplete: 3
        }
    );
    let entries = append_sites.sites().collect::<Vec<_>>();
    let [append] = entries.as_slice() else {
        panic!("expected exactly one stored append site");
    };
    assert_ne!(append.destination.local, append.source.local);
    assert_ne!(append.destination.offset, append.source.offset);
    assert_eq!(
        (
            append.destination.width,
            append.source.width,
            append.success.width
        ),
        (8, 8, 1)
    );
    assert_eq!(
        (
            append.max_initialized_bytes,
            append.success_reply,
            append.allocation_denial_reply
        ),
        (64, 0, -7)
    );
    for len in 0..=3 {
        for mask in 0..(1usize << len) {
            let schedule = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let reference = run_module(&module, &schedule, ir::MAX_WORK as u64).unwrap();
            let report = evaluate_composed_text_graph(&graph, &schedule);
            assert_eq!(report.responses_consumed, reference.reserves_consumed);
            assert_eq!(
                report.steps,
                reference
                    .steps
                    .iter()
                    .map(|s| ComposedByteStep {
                        site: site(s.site),
                        event: event(&module, &s.event),
                        live: live(&module, &s.live)
                    })
                    .collect::<Vec<_>>()
            );
            assert_eq!(report.live, live(&module, &reference.live));
            let expected = match schedule.as_slice() {
                [R::Denied, ..] => Some(20),
                [R::Available, R::Denied, ..] => Some(21),
                [R::Available, R::Available, R::Denied] => Some(22),
                [R::Available, R::Available, R::Available] => Some(42),
                _ => None,
            };
            match reference.completion {
                ModuleCompletion::Returned(Some(Value::U8(status))) => {
                    assert_eq!(Some(status), expected);
                    assert_eq!(report.completion, ComposedByteCompletion::Returned(status))
                }
                ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                    assert_eq!(expected, None);
                    assert!(matches!(
                        report.completion,
                        ComposedByteCompletion::Stopped {
                            error: SequenceByteError::MissingResponse,
                            ..
                        }
                    ))
                }
                other => panic!("unexpected append outcome {other:?}"),
            }
            for step in &report.steps {
                if let E::TextAppend {
                    before,
                    source,
                    after,
                    response,
                    success,
                    ..
                } = &step.event
                {
                    assert_eq!(before.initialized, [194, 128]);
                    assert_eq!(source.initialized, [226, 130, 172]);
                    assert_eq!(before.identity, after.identity);
                    assert!(step.live.iter().any(|o| o.owner == *source));
                    if *success {
                        assert_eq!(*response, Some(R::Available));
                        assert_eq!(after.initialized, [194, 128, 226, 130, 172]);
                        assert_eq!(after.byte_capacity, 5);
                    } else {
                        assert_eq!(*response, Some(R::Denied));
                        assert_eq!(after, before);
                    }
                }
            }
        }
    }
}

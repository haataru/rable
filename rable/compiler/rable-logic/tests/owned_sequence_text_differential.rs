//! Differential UTF-8 owner histories. Compare proof replay to independent
//! source execution and literal UTF-8 boundary data, never proof-derived
//! expectations. Model-only: no actual allocation on the host or codegen.
use rable_logic::{
    SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation,
    SequenceModuleProofError, SequenceModuleResult, SequenceModuleSite, SequenceOwnerSnapshot,
    SequenceSite, TextConversionKind as ProofConversion, prepare_composed_byte_graph,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, OwnerFlavor as F, Value};
use rable_semantics::{
    owned_sequence_reference::{
        Event, Fault, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleReport,
        ModuleResult, ModuleSite, Snapshot, TextConversionKind as C, run_module,
    },
    resource_reference::ReserveResponse as R,
};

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
fn snapshot(s: &Snapshot) -> SequenceOwnerSnapshot {
    SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    }
}
fn argument(a: &ModuleArgument) -> SequenceModuleArgument {
    match a {
        ModuleArgument::Copy(v) => SequenceModuleArgument::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleArgument::Take(s) => SequenceModuleArgument::Take(snapshot(s)),
        ModuleArgument::Share(s) => SequenceModuleArgument::Share(snapshot(s)),
        ModuleArgument::Mut(s) => SequenceModuleArgument::Mut(snapshot(s)),
    }
}
fn result(r: &ModuleResult) -> SequenceModuleResult {
    match r {
        ModuleResult::Unit => SequenceModuleResult::Unit,
        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleResult::Owner(s) => SequenceModuleResult::Owner(snapshot(s)),
    }
}
// Only a genuinely complete independent source observation has a proof row.
// Every owner-bearing call and conversion is compared in original order.
fn project(report: &ModuleReport) -> Option<SequenceModuleObservation> {
    let ModuleCompletion::Returned(value) = &report.completion else {
        return None;
    };
    assert!(report.live.is_empty());
    let mut events = vec![];
    for step in &report.steps {
        let at = site(step.site);
        match &step.event {
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } if matches!(dest, ir::CallDest::Owner(_))
                || arguments.iter().any(|a| {
                    matches!(
                        a,
                        ModuleArgument::Take(_) | ModuleArgument::Share(_) | ModuleArgument::Mut(_)
                    )
                }) =>
            {
                events.push(SequenceModuleEvent::OwnerCall {
                    site: at,
                    callee: *callee,
                    callee_activation: *callee_activation,
                    arguments: arguments.iter().map(argument).collect(),
                    dest: *dest,
                })
            }
            ModuleEvent::LoanStart { .. } | ModuleEvent::LoanEnd { .. } => {
                panic!("text-only fixture received loan")
            }
            ModuleEvent::Operation(Event::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            }) => events.push(SequenceModuleEvent::TextConversion {
                site: at,
                source: *source,
                before: snapshot(before),
                dest: *dest,
                after: snapshot(after),
                kind: match kind {
                    C::IntoBytes => ProofConversion::IntoBytes,
                    C::Utf8Ok => ProofConversion::Utf8Ok,
                    C::Utf8Err => ProofConversion::Utf8Err,
                },
            }),
            ModuleEvent::Operation(Event::Reserve {
                response: Some(r), ..
            }) => events.push(SequenceModuleEvent::Growth {
                site: at,
                outcome: match r {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            }),
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                assert!(*relation_holds);
                events.push(SequenceModuleEvent::Return {
                    site: at,
                    caller: caller.map(site),
                    arguments: arguments.iter().map(argument).collect(),
                    return_value: result(value),
                });
            }
            _ => (),
        }
    }
    Some(SequenceModuleObservation {
        events,
        return_value: value.clone(),
    })
}
fn run(module: &ir::SequenceModule, responses: &[R]) -> ModuleReport {
    run_module(module, responses, ir::MAX_WORK as u64).unwrap()
}
fn octets(snapshot: &Snapshot) -> Vec<u8> {
    snapshot
        .initialized
        .iter()
        .map(|v| match v {
            Value::U8(n) => *n,
            _ => panic!("text owner had non-octet"),
        })
        .collect()
}
fn fixture(payload: &[u8], capacity: usize, peer_growth: bool) -> String {
    let mut pushes = String::new();
    for (i, b) in payload.iter().enumerate() {
        pushes.push_str(&format!("let pushed{i}:bool=vec_try_push(&mut bytes,{b}); if pushed{i} {{}} else {{vec_drop(peer);vec_drop(bytes);return 77;}}\n"));
    }
    let mut reads = String::new();
    for i in 0..payload.len() {
        reads.push_str(&format!("let octet{i}:u8=string_byte_at(&returned,{i});\n"));
    }
    let peer = if peer_growth {
        "let p:bool=vec_try_reserve(&mut peer,1);if p {let stored:bool=vec_try_push(&mut peer,65535);} else {} let larger:bool=vec_try_reserve(&mut peer,2);"
    } else {
        ""
    };
    format!(
        r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{{proof_same_owner(result,old(text))}}
ensures{{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}}
{{let n:u64=string_byte_len(&text);return text;}}
#[verified] fn keep_raw(raw:Vec<u8>)->Vec<u8> effects [Alloc]
ensures{{proof_same_owner(result,old(raw))}}
ensures{{proof_cap(result)==proof_cap(old(raw)) && proof_prefix(result)==proof_prefix(old(raw))}}
{{return raw;}}
#[verified] fn main()->u8 effects [Alloc] ensures{{result==20 || result==42 || result==99}}
{{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,{capacity});
 if ready {{}} else {{vec_drop(peer);vec_drop(bytes);return 20;}}
 {pushes}
 {peer}
 match string_try_from_utf8(bytes) {{
  Result::<String, Vec<u8>>::Ok(text)=>{{
    let returned:String=keep(text);
    let length:u64=string_byte_len(&returned);
    {reads}
    let restored:Vec<u8>=string_into_bytes(returned);
    let restored_length:u64=vec_len(&restored);
    vec_drop(restored);vec_drop(peer);return 42;
  }},
  Result::<String, Vec<u8>>::Err(raw)=>{{
    let returned:Vec<u8>=keep_raw(raw);
    let length:u64=vec_len(&returned);
    vec_drop(returned);vec_drop(peer);return 99;
  }},
 }}
}}
"#
    )
}
fn conversions(report: &ModuleReport) -> Vec<(C, &Snapshot, &Snapshot)> {
    let mut result = vec![];
    for row in &report.steps {
        let ids = row
            .live
            .iter()
            .map(|s| s.owner.id)
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(ids.len(), row.live.len());
        if let ModuleEvent::Operation(Event::TextConversion {
            source,
            before,
            dest,
            after,
            kind,
        }) = &row.event
        {
            assert_eq!(before.local, *source);
            assert_eq!(after.local, *dest);
            assert_ne!(source, dest);
            assert_eq!(before.id, after.id);
            assert_eq!(before.capacity, after.capacity);
            assert_eq!(before.shape, after.shape);
            assert_eq!(before.initialized, after.initialized);
            let expected = match kind {
                C::IntoBytes => (F::Utf8Text, F::Vector),
                C::Utf8Ok => (F::Vector, F::Utf8Text),
                C::Utf8Err => (F::Vector, F::Vector),
            };
            assert_eq!((before.flavor, after.flavor), expected);
            assert!(!row.live.iter().any(|s| s.activation == row.site.activation
                && s.function == row.site.function
                && s.owner.local == *source));
            assert!(row.live.iter().any(|s| s.activation == row.site.activation
                && s.function == row.site.function
                && s.owner == *after));
            assert_eq!(row.site.op.is_some(), *kind == C::IntoBytes);
            result.push((*kind, before, after));
        }
    }
    result
}
fn check(
    report: &ModuleReport,
    bytes: &[u8],
    capacity: u64,
    valid: bool,
    peer_available: bool,
    peer_capacity: u64,
    consumed: usize,
) {
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(Value::U8(if valid { 42 } else { 99 })))
    );
    assert_eq!(report.reserves_consumed, consumed);
    assert_eq!(report.peak_owners, 2);
    assert!(report.live.is_empty());
    let events = conversions(report);
    assert_eq!(
        events.iter().map(|(k, _, _)| *k).collect::<Vec<_>>(),
        if valid {
            vec![C::Utf8Ok, C::IntoBytes]
        } else {
            vec![C::Utf8Err]
        }
    );
    for (_, before, after) in events {
        assert_eq!(before.id.generation(), 0);
        assert_eq!(after.id.generation(), 0);
        assert_eq!(before.capacity, capacity);
        assert_eq!(octets(before), bytes);
        assert_eq!(octets(after), bytes);
    }
    let calls = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Call { arguments, .. } => Some(arguments),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 1);
    let [ModuleArgument::Take(call)] = calls[0].as_slice() else {
        panic!("expected sole owner argument")
    };
    assert_eq!(call.id.generation(), 0);
    assert_eq!(call.flavor, if valid { F::Utf8Text } else { F::Vector });
    assert_eq!(octets(call), bytes);
    assert_eq!(call.capacity, capacity);
    assert!(report.steps.iter().any(|s|matches!(&s.event,ModuleEvent::Return{value:ModuleResult::Owner(o),relation_holds:true,..} if s.site.activation==1&&o.id==call.id&&o.owner_type()==call.owner_type()&&o.capacity==capacity&&octets(o)==bytes)));
    let actual_bytes = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Operation(Event::TextAt { index, value, .. }) => {
                Some((*index, value.value.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if valid {
        assert_eq!(
            actual_bytes,
            bytes
                .iter()
                .enumerate()
                .map(|(i, b)| (i as u64, Value::U8(*b)))
                .collect::<Vec<_>>()
        );
        let lengths = report
            .steps
            .iter()
            .filter_map(|s| match s.event {
                ModuleEvent::Operation(Event::TextLen { length, .. }) => Some(length),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(lengths, [bytes.len() as u64; 2]);
    } else {
        assert!(actual_bytes.is_empty());
    }
    for row in report.steps.iter().filter(|s| {
        s.site.activation == 1
            || matches!(
                s.event,
                ModuleEvent::Operation(Event::TextConversion { .. })
            )
    }) {
        let peer = row
            .live
            .iter()
            .find(|r| r.owner.id.generation() == 1)
            .unwrap();
        assert_eq!(peer.activation, 0);
        assert_eq!(peer.owner.flavor, F::Vector);
        assert_eq!(peer.owner.capacity, peer_capacity);
        assert_eq!(
            peer.owner.initialized,
            if peer_available {
                vec![Value::U16(u16::MAX)]
            } else {
                vec![]
            }
        );
    }
    let drops = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Operation(Event::Drop { retired }) => Some(retired),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(drops.len(), 2);
    assert_eq!(drops[0].id.generation(), 0);
    assert_eq!(drops[0].flavor, F::Vector);
    assert_eq!(drops[0].capacity, capacity);
    assert_eq!(octets(drops[0]), bytes);
    assert_eq!(drops[1].id.generation(), 1);
}
#[test]
fn strict_utf8_literal_boundaries_preserve_owner_and_peer_all_histories() {
    let cases: &[(&[u8], bool)] = &[
        (b"", true),
        (b"\0\n\x7f", true),
        (&[0xc2, 0x80], true),
        (&[0xdf, 0xbf], true),
        (&[0xe0, 0xa0, 0x80], true),
        (&[0xed, 0x9f, 0xbf], true),
        (&[0xee, 0x80, 0x80], true),
        (&[0xef, 0xbf, 0xbf], true),
        (&[0xf0, 0x90, 0x80, 0x80], true),
        (&[0xf4, 0x8f, 0xbf, 0xbf], true),
        (&[b'a', 0, 0xc3, 0xa9, 0xf0, 0x9f, 0x98, 0x80], true),
        (&[0x80], false),
        (&[0xc0, 0xaf], false),
        (&[0xc1, 0xbf], false),
        (&[0xc2], false),
        (&[0xc2, 0x20], false),
        (&[0xe2, 0x82], false),
        (&[0xe0, 0x9f, 0xbf], false),
        (&[0xed, 0xa0, 0x80], false),
        (&[0xf0, 0x90, 0x80], false),
        (&[0xf0, 0x8f, 0xbf, 0xbf], false),
        (&[0xf4, 0x90, 0x80, 0x80], false),
        (&[0xf5, 0x80, 0x80, 0x80], false),
        (&[0xff], false),
        (&[b'a', 0x80, b'z'], false),
        (&[0xc3, 0xa9, 0x80], false),
    ];
    for &(bytes, valid) in cases {
        let capacity = bytes.len() + 2;
        let module = lower(&fixture(bytes, capacity, true));
        compare_all(&module, 3, 5, |report, schedule| {
            if schedule[0] == R::Denied {
                assert_eq!(
                    report.completion,
                    ModuleCompletion::Returned(Some(Value::U8(20)))
                );
                assert_eq!(report.reserves_consumed, 1);
                assert!(conversions(report).is_empty());
                assert!(report.live.is_empty());
            } else {
                let peer_capacity = if schedule[2] == R::Available {
                    2
                } else {
                    u64::from(schedule[1] == R::Available)
                };
                check(
                    report,
                    bytes,
                    capacity as u64,
                    valid,
                    schedule[1] == R::Available,
                    peer_capacity,
                    3,
                );
            }
        });
    }
    // Fresh empty zero-capacity text has no positive growth response;
    // the initialized interval (not the capacity) governs UTF-8 validity.
    let zero = lower(&fixture(b"", 0, false));
    compare_all(&zero, 0, 1, |report, _| {
        check(report, b"", 0, true, false, 0, 0)
    });
}
#[test]
fn truncated_err_preserves_raw_owner_then_appends_and_retries_ok() {
    const SOURCE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut bytes,3);
 if ready {} else {vec_drop(bytes);return 20;}
 let a:bool=vec_try_push(&mut bytes,226);let b:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String, Vec<u8>>::Ok(text)=>{string_drop(text);return 99;},
  Result::<String, Vec<u8>>::Err(raw)=>{
   let mut repaired:Vec<u8>=raw;let pushed:bool=vec_try_push(&mut repaired,172);
   match string_try_from_utf8(repaired) {
    Result::<String, Vec<u8>>::Ok(text)=>{let restored:Vec<u8>=string_into_bytes(text);vec_drop(restored);return 42;},
    Result::<String, Vec<u8>>::Err(raw_again)=>{vec_drop(raw_again);return 99;},
   }
  },
 }
}
"#;
    let module = lower(SOURCE);
    let report = run(&module, &[R::Available]);
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(Value::U8(42)))
    );
    assert_eq!(report.reserves_consumed, 1);
    assert!(report.live.is_empty());
    let values = conversions(&report);
    assert_eq!(values.len(), 3);
    for (i, (kind, before, after)) in values.iter().enumerate() {
        assert_eq!(*kind, [C::Utf8Err, C::Utf8Ok, C::IntoBytes][i]);
        assert_eq!(before.id.generation(), 0);
        assert_eq!(after.id.generation(), 0);
        assert_eq!(before.capacity, 3);
        assert_eq!(
            octets(before),
            if i == 0 {
                vec![226, 130]
            } else {
                vec![226, 130, 172]
            }
        );
    }
    compare_all(&module, 1, 2, |report, schedule| {
        assert_eq!(
            report.completion,
            if schedule[0] == R::Available {
                ModuleCompletion::Returned(Some(Value::U8(42)))
            } else {
                ModuleCompletion::Returned(Some(Value::U8(20)))
            }
        );
    });
    let denied = run(&module, &[R::Denied]);
    assert_eq!(
        denied.completion,
        ModuleCompletion::Returned(Some(Value::U8(20)))
    );
    assert!(conversions(&denied).is_empty());
}
#[test]
fn text_byte_read_outside_initialized_prefix_and_incomplete_growth_are_distinct() {
    let source = fixture(&[0xc3, 0xa9], 4, false)
        .replace("string_byte_at(&returned,0)", "string_byte_at(&returned,2)");
    let module = lower(&source);
    let missing = run(&module, &[]);
    assert_eq!(
        missing.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    assert_eq!(missing.reserves_consumed, 0);
    assert!(conversions(&missing).is_empty());
    let fault = run(&module, &[R::Available]);
    assert_eq!(
        fault.completion,
        ModuleCompletion::Fault(Fault::IndexOutsidePrefix)
    );
    assert!(matches!(
        verify_sequence_module(&module),
        Err(SequenceModuleProofError::Transition { .. })
    ));
    assert!(project(&missing).is_none());
    assert!(project(&fault).is_none());
    assert_eq!(fault.reserves_consumed, 1);
    assert_eq!(conversions(&fault).len(), 1);
    assert!(
        !fault
            .steps
            .iter()
            .any(|s| matches!(s.event, ModuleEvent::Operation(Event::TextAt { .. })))
    );
    let text = fault
        .live
        .iter()
        .find(|x| x.owner.flavor == F::Utf8Text)
        .unwrap();
    assert_eq!(octets(&text.owner), [0xc3, 0xa9]);
    assert_eq!(text.owner.capacity, 4);
}
#[test]
fn forged_raw_operation_on_text_and_unselected_payload_role_reject_before_execution() {
    let source = fixture(b"a", 3, false);
    let module = lower(&source);
    let mut wrong = module.clone();
    let entry = wrong.entry;
    let op = wrong.functions[entry]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find(|o| matches!(o, ir::Op::TextLen { .. }))
        .unwrap();
    let ir::Op::TextLen { owner, dest } = *op else {
        unreachable!()
    };
    *op = ir::Op::Len { owner, dest };
    assert!(matches!(
        verify_sequence_module(&wrong),
        Err(SequenceModuleProofError::Structural(_))
    ));
    assert!(run_module(&wrong, &[R::Available], ir::MAX_WORK as u64).is_err());
    let mut wrong = module;
    let entry = wrong.entry;
    let err = wrong.functions[entry]
        .blocks
        .iter()
        .find_map(|b| match b.exit {
            ir::Exit::TryFromUtf8 { err_dest, .. } => Some(err_dest),
            _ => None,
        })
        .unwrap();
    let shape = wrong.functions[entry].locals[err].kind.shape();
    wrong.functions[entry].locals[err].kind = ir::LocalKind::Owner(ir::OwnerType::text(shape));
    assert!(matches!(
        verify_sequence_module(&wrong),
        Err(SequenceModuleProofError::Structural(_))
    ));
    assert!(run_module(&wrong, &[R::Available], ir::MAX_WORK as u64).is_err());
}

fn compare_all(
    module: &ir::SequenceModule,
    k: usize,
    paths: usize,
    literal: impl Fn(&ModuleReport, &[R]),
) {
    let proof = verify_sequence_module(module).unwrap();
    // Text remains a proof/reference feature. Existing vector byte-machine
    // preparation must decline precisely the same proven source, even if a
    // particular allocation response path never reaches text.
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
    let mut expected = Vec::<(Vec<R>, SequenceModuleObservation)>::new();
    for mask in 0..(1usize << k) {
        let responses = (0..k)
            .map(|i| {
                if mask & (1usize << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect::<Vec<_>>();
        let row = run(module, &responses);
        literal(&row, &responses);
        assert!(row.reserves_consumed <= k);
        assert!(row.peak_owners <= proof.bounds().peak_owners);
        assert!(row.peak_depth <= proof.bounds().call_depth);
        assert!(row.peak_cells <= proof.bounds().peak_cells as u64);
        let observation = project(&row).expect("all full histories genuinely complete");
        let consumed = responses[..row.reserves_consumed].to_vec();
        if let Some((_, past)) = expected.iter().find(|(s, _)| s == &consumed) {
            assert_eq!(past, &observation);
        } else {
            expected.push((consumed, observation));
        }
    }
    assert_eq!(expected.len(), paths);
    assert_eq!(proof.normal_paths(), paths);
    let mut unmatched = expected.iter().map(|(_, row)| row).collect::<Vec<_>>();
    for actual in proof.observations() {
        let i = unmatched
            .iter()
            .position(|want| *want == actual)
            .expect("exact text/owner-call/return/growth history");
        unmatched.swap_remove(i);
    }
    assert!(unmatched.is_empty());
    // Every shorter input prefix is either an exact completed source history
    // (first denial), or provably missing a required reply. No other error
    // and no partial observation may stand in for a successful proof row.
    for len in 0..k {
        for mask in 0..(1usize << len) {
            let responses = (0..len)
                .map(|i| {
                    if mask & (1usize << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let row = run(module, &responses);
            if let Some(history) = project(&row) {
                let consumed = &responses[..row.reserves_consumed];
                assert!(
                    expected
                        .iter()
                        .any(|(s, want)| s.as_slice() == consumed && want == &history)
                );
                assert!(proof.observations().contains(&history));
            } else {
                assert_eq!(
                    row.completion,
                    ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                );
                assert_eq!(row.reserves_consumed, len);
                assert!(
                    expected
                        .iter()
                        .any(|(s, _)| s.starts_with(&responses) && s.len() > len)
                );
            }
        }
    }
}

#[test]
fn false_text_return_is_refuted_and_independent_reference_does_not_resume() {
    let source = fixture(&[0xc3, 0xa9], 4, false).replace(
        "proof_prefix(result)==proof_prefix(old(text))",
        "proof_prefix(result)==[0,0]",
    );
    let module = lower(&source);
    assert!(matches!(verify_sequence_module(&module),
        Err(SequenceModuleProofError::UnexpectedOwnerReturn{arguments,actual,..})
        if matches!(&arguments[..], [SequenceModuleArgument::Take(s)] if s.flavor == F::Utf8Text && s.identity == 0 && s.prefix == [Value::U8(195), Value::U8(169)])
        && matches!(actual.as_ref(), SequenceModuleResult::Owner(s) if s.flavor == F::Utf8Text && s.identity == 0 && s.prefix == [Value::U8(195), Value::U8(169)])));
    let report = run(&module, &[R::Available]);
    assert!(
        matches!(report.completion, ModuleCompletion::Postcondition { site } if site.activation == 1)
    );
    assert!(project(&report).is_none());
    assert!(matches!(&report.steps.last().unwrap().event,
        ModuleEvent::Return { value: ModuleResult::Owner(s), relation_holds: false, .. }
        if s.flavor == F::Utf8Text && s.id.generation() == 0 && octets(s) == [195,169]));
    assert!(
        !report
            .steps
            .iter()
            .any(|s| matches!(s.event, ModuleEvent::Resume { .. }))
    );
    assert_eq!(conversions(&report).len(), 1);
}

#[test]
fn false_invalid_branch_contract_is_refuted_by_actual_err_history() {
    let source = fixture(&[0xed, 0xa0, 0x80], 5, false).replace(
        "result==20 || result==42 || result==99",
        "result==20 || result==42",
    );
    let module = lower(&source);
    assert!(matches!(verify_sequence_module(&module),
        Err(SequenceModuleProofError::UnexpectedReturn{site,actual,..})
        if site.activation==0 && actual.as_deref()==Some(&Value::U8(99))));
    let report = run(&module, &[R::Available]);
    assert!(
        matches!(report.completion, ModuleCompletion::Postcondition { site } if site.activation==0)
    );
    assert!(project(&report).is_none());
    let history = conversions(&report);
    assert_eq!(history.len(), 1);
    let (kind, before, after) = history[0];
    assert_eq!(kind, C::Utf8Err);
    assert_eq!((before.flavor, after.flavor), (F::Vector, F::Vector));
    assert_eq!(octets(after), [0xed, 0xa0, 0x80]);
    assert_eq!(after.capacity, 5);
    assert!(matches!(&report.steps.last().unwrap().event,
        ModuleEvent::Return { value: ModuleResult::Copy(v), relation_holds: false, .. }
        if v.value==Value::U8(99)));
}

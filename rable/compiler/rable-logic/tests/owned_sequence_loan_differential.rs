//! Differential QA for exact whole-owner loan histories. Expected states
//! come from independent semantic execution, never the verifier's proof rows.
use rable_logic::{
    LoanBinding, LoanPlace, SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent,
    SequenceModuleObservation, SequenceModuleProofError, SequenceModuleResult, SequenceModuleSite,
    SequenceOwnerSnapshot, SequenceSite, prepare_composed_byte_graph,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, LoanMode, Value};
use rable_semantics::{
    owned_sequence_reference::{
        Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleLoanBinding,
        ModuleLoanPlace, ModuleReport, ModuleResult, ModuleSite, ModuleSnapshot, Snapshot,
        run_module,
    },
    resource_reference::ReserveResponse as R,
};
use std::collections::BTreeSet;

// Three independent positive allocation decisions. Main's initialized peer
// may have zero or one byte and must remain exact while a different owner is
// borrowed three times, with a Copy argument interleaved at the exclusive call.
const SCALAR: &str = r#"
#[verified] fn first(v:&Vec<i16>)->i16 effects [Alloc]
ensures{result==-32768}
{let item:i16=vec_at(v,0);return item;}
#[verified] fn append(v:&mut Vec<i16>, item:i16)->bool effects [Alloc]
ensures{result==true || result==false}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let added:bool=vec_try_push(v,item);return added;} else {return false;}
}
#[verified] fn main()->u64 effects [Alloc] ensures{result==0 || result==1 || result==2}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 0;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(values);return 99;}
 let mut peer:Vec<u8>=vec_empty::<u8>();
 let peer_ready:bool=vec_try_reserve(&mut peer,1);
 if peer_ready {let p:bool=vec_try_push(&mut peer,7);} else {}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(values);vec_drop(peer);return n;
}
"#;
// Distinct same-width nominal types, actual nonempty Shared prefix, one
// Exclusive append, and an owning Take returned through a nested Shared
// loan of that independently owned packet (never a forwarded formal loan).
const MIXED: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn inspect(packet:&Vec<i16>)->u64 effects [Alloc]
ensures{result==0}
{let count:u64=vec_len(packet);return count;}
#[verified] fn mixed(left:&Vec<Reading>,right:&mut Vec<Limit>,packet:Vec<i16>)->Vec<i16> effects [Alloc]
ensures{proof_same_owner(result,old(packet))}
ensures{proof_cap(result)==proof_cap(old(packet)) && proof_prefix(result)==proof_prefix(old(packet))}
{
 let count:u64=inspect(&packet);
 let row:Reading=vec_at(left,0);
 let ready:bool=vec_try_reserve(right,1);
 if ready {
   let value:Limit=new Limit{code:7,present:false,value:32767};
   let added:bool=vec_try_push(right,value);
 } else {}
 return packet;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut readings:Vec<Reading>=vec_empty::<Reading>();
 let ready:bool=vec_try_reserve(&mut readings,1);
 if ready {} else {vec_drop(readings);return 17;}
 let value:Reading=new Reading{code:173,present:true,value:-32768};
 let added:bool=vec_try_push(&mut readings,value);
 if added {} else {vec_drop(readings);return 99;}
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let packet:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let returned:Vec<i16>=mixed(&readings,&mut limits,packet);
 let count:u64=vec_len(&limits);
 vec_drop(returned);vec_drop(readings);vec_drop(limits);vec_drop(peer);return 42;
}
"#;
// Nested exclusive loan of an ordinary locally owned temporary, while
// outer Shared of a nonempty different owner and root peer stay suspended.
// A Unit-returning callee must restore the temporary before its caller reads.
const NESTED: &str = r#"
#[verified] fn fill(local:&mut Vec<u16>) effects [Alloc] ensures{true}
{
 let ready:bool=vec_try_reserve(local,1);
 if ready {let pushed:bool=vec_try_push(local,65535);} else {}
 return;
}
#[verified] fn inspect(v:&Vec<i16>)->u64 effects [Alloc] ensures{result==0 || result==1}
{
 let mut temporary:Vec<u16>=vec_empty::<u16>();
 fill(&mut temporary);
 let n:u64=vec_len(&temporary);
 let first:i16=vec_at(v,0);
 vec_drop(temporary);return n;
}
#[verified] fn main()->u64 effects [Alloc] ensures{result==0 || result==1}
{
 let mut first:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut first,1);
 if ready {} else {vec_drop(peer);vec_drop(first);return 0;}
 let added:bool=vec_try_push(&mut first,-32768);
 if added {} else {vec_drop(peer);vec_drop(first);return 99;}
 let answer:u64=inspect(&first);
 vec_drop(peer);vec_drop(first);return answer;
}
"#;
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
fn place(p: ModuleLoanPlace) -> LoanPlace {
    LoanPlace {
        function: p.function,
        activation: p.activation,
        local: p.local,
    }
}
fn binding(b: ModuleLoanBinding) -> LoanBinding {
    LoanBinding {
        lender: place(b.lender),
        holder: place(b.holder),
        mode: b.mode,
        shape: b.shape,
        identity: b.identity.generation(),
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
// Every owner-bearing call and loan transition is compared in original order.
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
            ModuleEvent::LoanStart { binding: b, before } => {
                events.push(SequenceModuleEvent::LoanStart {
                    site: at,
                    binding: binding(*b),
                    before: snapshot(before),
                })
            }
            ModuleEvent::LoanEnd { binding: b, after } => {
                events.push(SequenceModuleEvent::LoanEnd {
                    site: at,
                    binding: binding(*b),
                    after: snapshot(after),
                })
            }
            ModuleEvent::Operation(
                Event::TextConversion { .. }
                | Event::TextLen { .. }
                | Event::TextAt { .. }
                | Event::TextAppend { .. },
            ) => panic!("vector-only fixture received text"),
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
fn live_at(rows: &[ModuleSnapshot], p: ModuleLoanPlace) -> Option<&Snapshot> {
    rows.iter()
        .find(|r| {
            r.function == p.function && r.activation == p.activation && r.owner.local == p.local
        })
        .map(|r| &r.owner)
}
fn id_at(rows: &[ModuleSnapshot], id: u64) -> &ModuleSnapshot {
    rows.iter().find(|r| r.owner.id.generation() == id).unwrap()
}
fn loans(report: &ModuleReport) -> Vec<(ModuleLoanBinding, &Snapshot, &Snapshot)> {
    // Independently check the stronger reference lifetime/peer observations;
    // proof projection has no per-local internal live-state list.
    for row in &report.steps {
        let actual = row
            .live
            .iter()
            .map(|r| r.owner.id.generation())
            .collect::<BTreeSet<_>>();
        assert_eq!(actual.len(), row.live.len());
    }
    let mut result = vec![];
    let mut bindings = BTreeSet::new();
    for (begin, step) in report.steps.iter().enumerate() {
        let ModuleEvent::LoanStart { binding, before } = &step.event else {
            continue;
        };
        assert!(bindings.insert((
            binding.lender.activation,
            binding.lender.local,
            binding.holder.activation,
            binding.holder.local
        )));
        let (end, finish) = report
            .steps
            .iter()
            .enumerate()
            .skip(begin + 1)
            .find(|(_, s)| matches!(&s.event,ModuleEvent::LoanEnd{binding:b,..} if b==binding))
            .unwrap();
        let ModuleEvent::LoanEnd { after, .. } = &finish.event else {
            unreachable!()
        };
        assert_eq!(step.site, finish.site);
        assert_eq!(
            (step.site.function, step.site.activation),
            (binding.lender.function, binding.lender.activation)
        );
        assert_eq!(before.local, binding.lender.local);
        assert_eq!(after.local, binding.lender.local);
        assert_eq!(before.id, binding.identity);
        assert_eq!(after.id, binding.identity);
        assert_eq!(before.shape, binding.shape);
        assert_eq!(after.shape, binding.shape);
        let call=report.steps[..begin].iter().rfind(|row|row.site==step.site&&matches!(row.event,ModuleEvent::Call{callee_activation,..} if callee_activation==binding.holder.activation)).unwrap();
        let ModuleEvent::Call {
            callee, arguments, ..
        } = &call.event
        else {
            unreachable!()
        };
        assert_eq!(*callee, binding.holder.function);
        assert_eq!(live_at(&call.live, binding.lender), Some(before));
        assert!(arguments.iter().any(|a| match (a, binding.mode) {
            (ModuleArgument::Share(s), LoanMode::Shared)
            | (ModuleArgument::Mut(s), LoanMode::Exclusive) => s == before,
            _ => false,
        }));
        let (ret, return_step) = report.steps[..end]
            .iter()
            .enumerate()
            .rfind(|(_, row)| {
                row.site.activation == binding.holder.activation
                    && matches!(
                        row.event,
                        ModuleEvent::Return {
                            relation_holds: true,
                            ..
                        }
                    )
            })
            .unwrap();
        assert!(ret > begin);
        for row in &report.steps[begin..=ret] {
            assert!(live_at(&row.live, binding.lender).is_none());
            let holder = live_at(&row.live, binding.holder).unwrap();
            assert_eq!(holder.id, binding.identity);
            assert_eq!(holder.shape, binding.shape);
            if binding.mode == LoanMode::Shared {
                assert_eq!(snapshot(holder), snapshot(before));
            } else {
                assert!(holder.capacity >= before.capacity);
                assert!(holder.initialized.starts_with(&before.initialized));
            }
        }
        assert_eq!(
            snapshot(live_at(&return_step.live, binding.holder).unwrap()),
            snapshot(after)
        );
        assert_eq!(live_at(&finish.live, binding.lender), Some(after));
        assert!(live_at(&finish.live, binding.holder).is_none());
        let resume=report.steps[end..].iter().find(|row|row.site==finish.site&&matches!(row.event,ModuleEvent::Resume{callee_activation,..} if callee_activation==binding.holder.activation)).unwrap();
        assert_eq!(resume.live, finish.live);
        result.push((*binding, before, after));
    }
    assert_eq!(
        result.len(),
        report
            .steps
            .iter()
            .filter(|s| matches!(s.event, ModuleEvent::LoanEnd { .. }))
            .count()
    );
    result
}
fn check_peer(report: &ModuleReport, id: u64, capacity: u64, prefix: &[Value], activation: usize) {
    for row in &report.steps {
        if row.site.activation != activation && row.site.activation != 0 {
            let peer = id_at(&row.live, id);
            assert_eq!(peer.activation, activation);
            assert_eq!(peer.owner.capacity, capacity);
            assert_eq!(peer.owner.initialized, prefix);
        }
    }
}
fn schedules(k: usize) -> Vec<Vec<R>> {
    (0..(1usize << k))
        .map(|mask| {
            (0..k)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect()
        })
        .collect()
}
fn compare(source: &str, k: usize, paths: usize, check: impl Fn(&ModuleReport, &[R])) {
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
    let mut expected = vec![];
    let mut completed_schedules = vec![];
    for schedule in schedules(k) {
        let report = run_module(&module, &schedule, ir::MAX_WORK as u64).unwrap();
        let history = project(&report).expect("all full schedules complete");
        assert!(report.reserves_consumed <= schedule.len());
        assert!(report.peak_owners <= proof.bounds().peak_owners);
        assert!(report.peak_depth <= proof.bounds().call_depth);
        assert!(report.peak_cells <= proof.bounds().peak_cells as u64);
        check(&report, &schedule);
        let consumed = schedule[..report.reserves_consumed].to_vec();
        if let Some(i) = completed_schedules.iter().position(|s| s == &consumed) {
            assert_eq!(expected[i], history);
        } else {
            completed_schedules.push(consumed);
            expected.push(history);
        }
    }
    assert_eq!(expected.len(), paths);
    assert_eq!(proof.normal_paths(), paths);
    for row in proof.observations() {
        let i = expected
            .iter()
            .position(|want| want == row)
            .expect("exact independent call/loan/return/growth history");
        expected.swap_remove(i);
    }
    assert!(expected.is_empty());
    // Short first denial really completes; absence of a reply is distinct.
    let short = run_module(&module, &[R::Denied], ir::MAX_WORK as u64).unwrap();
    assert_eq!(short.reserves_consumed, 1);
    let row = project(&short).unwrap();
    assert!(proof.observations().contains(&row));
    for schedule in [&[][..], &[R::Available][..]] {
        let report = run_module(&module, schedule, ir::MAX_WORK as u64).unwrap();
        assert_eq!(
            report.completion,
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
        );
        assert_eq!(report.reserves_consumed, schedule.len());
        assert!(project(&report).is_none());
    }
}

#[test]
fn scalar_loans_exact_histories_with_initialized_or_empty_peer() {
    compare(SCALAR, 3, 5, |report, schedule| {
        let history = loans(report);
        if schedule[0] == R::Denied {
            assert_eq!(
                report.completion,
                ModuleCompletion::Returned(Some(Value::U64(0)))
            );
            assert_eq!(report.reserves_consumed, 1);
            assert!(history.is_empty());
            return;
        }
        let grown = schedule[2] == R::Available;
        assert_eq!(
            report.completion,
            ModuleCompletion::Returned(Some(Value::U64(if grown { 2 } else { 1 })))
        );
        assert_eq!(report.reserves_consumed, 3);
        assert_eq!(report.peak_owners, 2);
        assert_eq!(report.peak_depth, 2);
        let updated = if grown {
            vec![Value::I16(i16::MIN), Value::I16(i16::MAX)]
        } else {
            vec![Value::I16(i16::MIN)]
        };
        assert_eq!(history.len(), 3);
        for (i, (binding, before, after)) in history.iter().enumerate() {
            assert_eq!(binding.identity.generation(), 0);
            assert_eq!(binding.holder.activation, i + 1);
            assert_eq!(binding.lender.activation, 0);
            assert_eq!(
                binding.mode,
                if i == 1 {
                    LoanMode::Exclusive
                } else {
                    LoanMode::Shared
                }
            );
            assert_eq!(
                before.initialized,
                if i < 2 {
                    vec![Value::I16(i16::MIN)]
                } else {
                    updated.clone()
                }
            );
            assert_eq!(
                after.initialized,
                if i == 0 {
                    vec![Value::I16(i16::MIN)]
                } else {
                    updated.clone()
                }
            );
            assert_eq!(before.capacity, if i < 2 || !grown { 1 } else { 2 });
            assert_eq!(after.capacity, if i == 0 || !grown { 1 } else { 2 });
        }
        assert_eq!(history[0].0.lender, history[1].0.lender);
        assert_eq!(history[1].0.lender, history[2].0.lender);
        let peer = if schedule[1] == R::Available {
            vec![Value::U8(7)]
        } else {
            vec![]
        };
        check_peer(report, 1, u64::from(schedule[1] == R::Available), &peer, 0);
        let drops = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::Operation(Event::Drop { retired }) => Some(retired),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(drops.len(), 2);
        assert_eq!(drops[0].id.generation(), 0);
        assert_eq!(drops[0].initialized, updated);
        assert_eq!(drops[1].id.generation(), 1);
        assert_eq!(drops[1].initialized, peer);
    });
}
fn record(name: &str, code: u8, present: bool, reading: i16) -> Value {
    Value::Record {
        name: name.into(),
        fields: vec![Value::U8(code), Value::Bool(present), Value::I16(reading)],
    }
}
#[test]
fn mixed_nominal_loans_and_nested_shared_on_taken_packet_exact_histories() {
    compare(MIXED, 2, 3, |report, schedule| {
        let history = loans(report);
        if schedule[0] == R::Denied {
            assert_eq!(
                report.completion,
                ModuleCompletion::Returned(Some(Value::U8(17)))
            );
            assert!(history.is_empty());
            return;
        }
        assert_eq!(
            report.completion,
            ModuleCompletion::Returned(Some(Value::U8(42)))
        );
        assert_eq!(report.reserves_consumed, 2);
        assert_eq!(report.peak_owners, 4);
        assert_eq!(report.peak_depth, 3);
        assert_eq!(history.len(), 3);
        let (left, before, after) = history[0];
        assert_eq!(left.identity.generation(), 0);
        assert_eq!(left.mode, LoanMode::Shared);
        assert_eq!(left.holder.activation, 1);
        assert_eq!(before.capacity, 1);
        assert_eq!(before.initialized, [record("Reading", 173, true, i16::MIN)]);
        assert_eq!(before, after);
        let (right, before, after) = history[1];
        assert_eq!(right.identity.generation(), 1);
        assert_eq!(right.mode, LoanMode::Exclusive);
        assert_eq!(right.holder.activation, 1);
        assert_ne!(left.shape, right.shape);
        assert_eq!(before.capacity, 0);
        assert!(before.initialized.is_empty());
        let grown = schedule[1] == R::Available;
        assert_eq!(after.capacity, u64::from(grown));
        assert_eq!(
            after.initialized,
            if grown {
                vec![record("Limit", 7, false, i16::MAX)]
            } else {
                vec![]
            }
        );
        let (packet, before, after) = history[2];
        assert_eq!(packet.identity.generation(), 2);
        assert_eq!(packet.mode, LoanMode::Shared);
        assert_eq!(packet.lender.activation, 1);
        assert_eq!(packet.holder.activation, 2);
        assert_eq!(before, after);
        assert_eq!(before.capacity, 0);
        assert!(before.initialized.is_empty());
        check_peer(report, 3, 0, &[], 0);
        // Both outer loans remain held while a distinct owned packet is lent
        // to activation 2, and the actual owner return is installed before
        // either outer LoanEnd is observed.
        for row in report.steps.iter().filter(|s| s.site.activation == 2) {
            assert_eq!(id_at(&row.live, 0).activation, 1);
            assert_eq!(id_at(&row.live, 1).activation, 1);
            assert_eq!(id_at(&row.live, 2).activation, 2);
        }
        for row in &report.steps {
            if matches!(&row.event,ModuleEvent::LoanEnd{binding,..} if binding.holder.activation==1)
            {
                assert_eq!(id_at(&row.live, 0).activation, 0);
                assert_eq!(id_at(&row.live, 1).activation, 0);
                assert_eq!(id_at(&row.live, 2).activation, 0);
            }
        }
        let taken = report
            .steps
            .iter()
            .find_map(|s| match &s.event {
                ModuleEvent::Call { arguments, .. } if arguments.len() == 3 => Some(arguments),
                _ => None,
            })
            .unwrap();
        assert!(
            matches!(taken.as_slice(),[ModuleArgument::Share(a),ModuleArgument::Mut(b),ModuleArgument::Take(c)] if a.id.generation()==0&&b.id.generation()==1&&c.id.generation()==2)
        );
        assert!(report.steps.iter().any(|s|matches!(&s.event,ModuleEvent::Return{value:ModuleResult::Owner(o),relation_holds:true,..} if s.site.activation==1&&o.id.generation()==2&&o.initialized.is_empty())));
    });
}
#[test]
fn nested_exclusive_distinct_local_unit_return_restores_before_copy_result() {
    compare(NESTED, 2, 3, |report, schedule| {
        let history = loans(report);
        if schedule[0] == R::Denied {
            assert_eq!(
                report.completion,
                ModuleCompletion::Returned(Some(Value::U64(0)))
            );
            assert!(history.is_empty());
            return;
        }
        let grown = schedule[1] == R::Available;
        assert_eq!(
            report.completion,
            ModuleCompletion::Returned(Some(Value::U64(u64::from(grown))))
        );
        assert_eq!(report.reserves_consumed, 2);
        assert_eq!(report.peak_depth, 3);
        assert_eq!(report.peak_owners, 3);
        assert_eq!(history.len(), 2);
        let (shared, before, after) = history[0];
        assert_eq!(shared.mode, LoanMode::Shared);
        assert_eq!(shared.identity.generation(), 0);
        assert_eq!(shared.holder.activation, 1);
        assert_eq!(before, after);
        assert_eq!(before.initialized, [Value::I16(i16::MIN)]);
        let (exclusive, before, after) = history[1];
        assert_eq!(exclusive.mode, LoanMode::Exclusive);
        assert_eq!(exclusive.identity.generation(), 2);
        assert_eq!(exclusive.lender.activation, 1);
        assert_eq!(exclusive.holder.activation, 2);
        assert_eq!(before.capacity, 0);
        assert!(before.initialized.is_empty());
        assert_eq!(after.capacity, u64::from(grown));
        assert_eq!(
            after.initialized,
            if grown {
                vec![Value::U16(u16::MAX)]
            } else {
                vec![]
            }
        );
        check_peer(report, 1, 0, &[], 0);
        let returned = report
            .steps
            .iter()
            .position(|row| {
                row.site.activation == 2
                    && matches!(
                        row.event,
                        ModuleEvent::Return {
                            value: ModuleResult::Unit,
                            relation_holds: true,
                            ..
                        }
                    )
            })
            .unwrap();
        let restored = report
            .steps
            .iter()
            .position(
                |row| matches!(&row.event,ModuleEvent::LoanEnd{binding:b,..} if b==&exclusive),
            )
            .unwrap();
        let length = report
            .steps
            .iter()
            .enumerate()
            .find_map(|(i, row)| match &row.event {
                ModuleEvent::Operation(Event::Len { owner, length, .. })
                    if row.site.activation == 1 && *owner == exclusive.lender.local =>
                {
                    Some((i, *length))
                }
                _ => None,
            })
            .unwrap();
        assert!(returned < restored && restored < length.0);
        assert_eq!(length.1, u64::from(grown));
        assert!(matches!(
            report.steps[restored].event,
            ModuleEvent::LoanEnd { .. }
        ));
        assert_eq!(id_at(&report.steps[restored].live, 2).activation, 1);
    });
}
#[test]
fn false_shared_helper_contract_has_exact_counterexample_and_no_restoration() {
    let source = SCALAR.replace("ensures{result==-32768}", "ensures{result==0}");
    let module = lower(&source);
    assert!(
        matches!(verify_sequence_module(&module),Err(SequenceModuleProofError::UnexpectedOwnerReturn{arguments,actual,..}) if matches!(&arguments[..],[SequenceModuleArgument::Share(s)] if s.identity==0 && s.prefix==[Value::I16(i16::MIN)]) && matches!(actual.as_ref(),SequenceModuleResult::Copy{value:Value::I16(i16::MIN),..}))
    );
    let report = run_module(
        &module,
        &[R::Available, R::Denied, R::Available],
        ir::MAX_WORK as u64,
    )
    .unwrap();
    assert!(
        matches!(report.completion,ModuleCompletion::Postcondition{site} if site.activation==1)
    );
    assert!(project(&report).is_none());
    let last = report.steps.last().unwrap();
    assert!(
        matches!(&last.event,ModuleEvent::Return{relation_holds:false,value:ModuleResult::Copy(v),..} if v.value==Value::I16(i16::MIN))
    );
    assert!(!report.steps.iter().any(|s| matches!(
        s.event,
        ModuleEvent::LoanEnd { .. } | ModuleEvent::Resume { .. }
    )));
}
#[test]
fn forged_mode_denied_by_both_without_execution() {
    let mut module = lower(NESTED);
    let caller = module.entry;
    let args = module.functions[caller]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find_map(|op| match op {
            ir::Op::Call { args, .. } => Some(args),
            _ => None,
        })
        .unwrap();
    let [ir::CallArg::Share(local)] = args.as_slice() else {
        panic!("fixture Shared actual")
    };
    args[0] = ir::CallArg::Mut(*local);
    assert!(matches!(
        verify_sequence_module(&module),
        Err(SequenceModuleProofError::Structural(_))
    ));
    assert!(run_module(&module, &[R::Available; 2], ir::MAX_WORK as u64).is_err());
}

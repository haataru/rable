//! Independent source-backed evidence for call-scoped whole-owner loans.
//! No verifier result, native artifact, or host allocation is consulted.
use rable_mir::owned_sequence::{self as ir, CallArg, LoanMode, Op, SequenceModule, Value};
use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleLoanBinding,
    ModuleLoanPlace, ModuleReport, ModuleResult, ModuleSnapshot, Snapshot, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
const FUEL: u64 = 100_000;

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
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==173}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(values);return 99;}
 let mut peer:Vec<u8>=vec_empty::<u8>();
 let peer_ready:bool=vec_try_reserve(&mut peer,1);
 if peer_ready {let p:bool=vec_try_push(&mut peer,7);} else {}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let row_again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(values);vec_drop(peer);return 173;
}
"#;

const MIXED: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn carry(value:Vec<i16>)->Vec<i16> effects [Alloc]
ensures{proof_same_owner(result,old(value))}
ensures{proof_cap(result)==proof_cap(old(value)) && proof_prefix(result)==proof_prefix(old(value))}
{return value;}
#[verified] fn mixed(left:&Vec<Reading>,right:&mut Vec<Limit>,packet:Vec<i16>)->Vec<i16> effects [Alloc]
ensures{proof_same_owner(result,old(packet))}
ensures{proof_cap(result)==proof_cap(old(packet)) && proof_prefix(result)==proof_prefix(old(packet))}
{
 let saved:Vec<i16>=carry(packet);
 let n:u64=vec_len(left);
 let ready:bool=vec_try_reserve(right,1);
 if ready {
   let value:Limit=new Limit{code:7,present:true,value:-32768};
   let added:bool=vec_try_push(right,value);
 } else {}
 return saved;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let packet:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let result_packet:Vec<i16>=mixed(&readings,&mut limits,packet);
 let length:u64=vec_len(&limits);
 vec_drop(result_packet);vec_drop(readings);vec_drop(limits);vec_drop(peer);return 42;
}
"#;

fn lower(source: &str) -> SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn run(module: &SequenceModule, schedule: &[R]) -> ModuleReport {
    run_module(module, schedule, FUEL).unwrap()
}
fn owner_at(live: &[ModuleSnapshot], place: ModuleLoanPlace) -> &Snapshot {
    &live
        .iter()
        .find(|row| {
            row.function == place.function
                && row.activation == place.activation
                && row.owner.local == place.local
        })
        .unwrap()
        .owner
}
fn assert_unique(report: &ModuleReport) {
    for live in report
        .steps
        .iter()
        .map(|step| &step.live)
        .chain(std::iter::once(&report.live))
    {
        let mut ids = live.iter().map(|row| row.owner.id).collect::<Vec<_>>();
        let count = ids.len();
        ids.sort();
        ids.dedup();
        assert_eq!(ids.len(), count);
    }
}
fn expected_i16(prefix: &[i16]) -> Vec<Value> {
    prefix.iter().copied().map(Value::I16).collect()
}
fn assert_loan_position(
    report: &ModuleReport,
    binding: ModuleLoanBinding,
    before: &Snapshot,
    after: &Snapshot,
) {
    assert_eq!(before.id, binding.identity);
    assert_eq!(after.id, binding.identity);
    assert_eq!(before.local, binding.lender.local);
    assert_eq!(after.local, binding.lender.local);
    assert_eq!(before.shape, binding.shape);
    assert_eq!(after.shape, binding.shape);
    let (begin, start) = report
        .steps
        .iter()
        .enumerate()
        .find(|(_, s)| matches!(&s.event,ModuleEvent::LoanStart{binding:b,..} if *b==binding))
        .unwrap();
    let (end, finish) = report
        .steps
        .iter()
        .enumerate()
        .find(|(_, s)| matches!(&s.event,ModuleEvent::LoanEnd{binding:b,..} if *b==binding))
        .unwrap();
    assert_eq!(start.site, finish.site);
    assert_eq!(start.site.function, binding.lender.function);
    assert_eq!(start.site.activation, binding.lender.activation);
    let mut entry = before.clone();
    entry.local = binding.holder.local;
    assert_eq!(*owner_at(&start.live, binding.holder), entry);
    assert_eq!(*owner_at(&finish.live, binding.lender), *after);
    let (ret_index, ret) = report.steps[..end]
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
    for step in &report.steps[begin..=ret_index] {
        let actual = owner_at(&step.live, binding.holder);
        assert_eq!(actual.id, binding.identity);
        assert!(
            !step
                .live
                .iter()
                .any(|r| r.activation == binding.lender.activation
                    && r.owner.local == binding.lender.local)
        );
        if binding.mode == LoanMode::Shared {
            assert_eq!(actual, &entry);
        }
    }
    let mut returned = after.clone();
    returned.local = binding.holder.local;
    assert_eq!(*owner_at(&ret.live, binding.holder), returned);
    let call=report.steps[..begin].iter().rfind(|row|row.site==start.site&&matches!(row.event,ModuleEvent::Call{callee_activation,..} if callee_activation==binding.holder.activation)).unwrap();
    assert_eq!(*owner_at(&call.live, binding.lender), *before);
    let resume=report.steps[end..].iter().find(|row|row.site==finish.site&&matches!(row.event,ModuleEvent::Resume{callee_activation,..} if callee_activation==binding.holder.activation)).unwrap();
    assert_eq!(resume.live, finish.live);
}

#[test]
fn exact_scalar_shared_exclusive_shared_trace_all_growth_histories() {
    let module = lower(SCALAR);
    for mask in 0..8 {
        let schedule = std::array::from_fn::<_, 3, _>(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        });
        let report = run(&module, &schedule);
        assert_unique(&report);
        assert!(report.live.is_empty());
        if schedule[0] == R::Denied {
            assert_eq!(
                report.completion,
                ModuleCompletion::Returned(Some(Value::U8(17)))
            );
            assert_eq!(report.reserves_consumed, 1);
            assert!(!report.steps.iter().any(|step| matches!(
                step.event,
                ModuleEvent::LoanStart { .. }
                    | ModuleEvent::LoanEnd { .. }
                    | ModuleEvent::Call { .. }
            )));
            continue;
        }
        assert_eq!(
            report.completion,
            ModuleCompletion::Returned(Some(Value::U8(173)))
        );
        assert_eq!(report.reserves_consumed, 3);
        assert_eq!(report.peak_owners, 2);
        assert_eq!(report.peak_depth, 2);
        let starts = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::LoanStart { binding, before } => Some((*binding, before)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let ends = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::LoanEnd { binding, after } => Some((*binding, after)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(starts.len(), 3);
        assert_eq!(ends.len(), 3);
        let final_prefix = if schedule[2] == R::Available {
            expected_i16(&[-32768, 32767])
        } else {
            expected_i16(&[-32768])
        };
        for (i, ((binding, before), (restored, after))) in starts.iter().zip(&ends).enumerate() {
            assert_eq!(binding, restored);
            assert_eq!(binding.identity.generation(), 0);
            assert_eq!(binding.holder.activation, i + 1);
            assert_eq!(binding.holder.function, [0, 1, 0][i]);
            assert_eq!(binding.lender.activation, 0);
            assert_eq!(binding.lender.function, module.entry);
            assert_eq!(
                binding.mode,
                [LoanMode::Shared, LoanMode::Exclusive, LoanMode::Shared][i]
            );
            assert_eq!(
                before.initialized,
                if i == 2 {
                    final_prefix.clone()
                } else {
                    expected_i16(&[-32768])
                }
            );
            assert_eq!(
                after.initialized,
                if i == 0 {
                    expected_i16(&[-32768])
                } else {
                    final_prefix.clone()
                }
            );
            assert_eq!(
                before.capacity,
                if i == 2 && schedule[2] == R::Available {
                    2
                } else {
                    1
                }
            );
            assert_eq!(
                after.capacity,
                if i > 0 && schedule[2] == R::Available {
                    2
                } else {
                    1
                }
            );
            assert_loan_position(&report, *binding, before, after);
        }
        let call_args = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::Call { arguments, .. } => Some(arguments),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(matches!(
            call_args[0].as_slice(),
            [ModuleArgument::Share(_)]
        ));
        assert!(
            matches!(call_args[1].as_slice(),[ModuleArgument::Mut(_),ModuleArgument::Copy(v)] if v.value==Value::I16(32767))
        );
        assert!(matches!(
            call_args[2].as_slice(),
            [ModuleArgument::Share(_)]
        ));
        let peer = report
            .steps
            .iter()
            .find(|row| matches!(row.event, ModuleEvent::LoanStart { .. }))
            .unwrap()
            .live
            .iter()
            .find(|r| r.owner.id.generation() == 1)
            .unwrap()
            .clone();
        assert_eq!(
            peer.owner.initialized,
            if schedule[1] == R::Available {
                vec![Value::U8(7)]
            } else {
                vec![]
            }
        );
        for row in &report.steps {
            if row.site.activation != 0
                || matches!(
                    row.event,
                    ModuleEvent::LoanStart { .. } | ModuleEvent::LoanEnd { .. }
                )
            {
                assert!(row.live.contains(&peer));
            }
        }
        let reads = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::Operation(Event::At { value, .. }) => Some(&value.value),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(reads, [&Value::I16(-32768), &Value::I16(-32768)]);
        let returned = report
            .steps
            .iter()
            .find(|row| row.site.function == 1 && matches!(row.event, ModuleEvent::Return { .. }))
            .unwrap();
        assert!(
            matches!(&returned.event,ModuleEvent::Return{value:ModuleResult::Copy(v),relation_holds:true,..} if v.value==Value::Bool(schedule[2]==R::Available))
        );
    }
}

#[test]
fn simultaneous_nominal_loans_and_taken_nested_owner_restore_atomically() {
    let module = lower(MIXED);
    for reply in [R::Available, R::Denied] {
        let report = run(&module, &[reply]);
        assert_unique(&report);
        assert_eq!(
            report.completion,
            ModuleCompletion::Returned(Some(Value::U8(42)))
        );
        assert_eq!(report.peak_owners, 4);
        assert_eq!(report.peak_depth, 3);
        assert_eq!(report.reserves_consumed, 1);
        assert!(report.live.is_empty());
        let starts = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::LoanStart { binding, before } => Some((row, *binding, before)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let ends = report
            .steps
            .iter()
            .filter_map(|row| match &row.event {
                ModuleEvent::LoanEnd { binding, after } => Some((row, *binding, after)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(starts.len(), 2);
        assert_eq!(ends.len(), 2);
        assert_eq!(starts[0].0.live, starts[1].0.live);
        assert_eq!(ends[0].0.live, ends[1].0.live);
        assert_ne!(starts[0].1.shape, starts[1].1.shape);
        assert_eq!(starts[0].1.mode, LoanMode::Shared);
        assert_eq!(starts[1].1.mode, LoanMode::Exclusive);
        assert_eq!(starts[0].1.identity.generation(), 0);
        assert_eq!(starts[1].1.identity.generation(), 1);
        for ((_, binding, before), (_, restored, after)) in starts.iter().zip(&ends) {
            assert_eq!(binding, restored);
            assert_eq!(before.capacity, 0);
            assert!(before.initialized.is_empty());
            assert_loan_position(&report, *binding, before, after);
        }
        assert_eq!(ends[0].2, starts[0].2);
        assert_eq!(ends[1].2.capacity, u64::from(reply == R::Available));
        assert_eq!(
            ends[1].2.initialized,
            if reply == R::Available {
                vec![Value::Record {
                    name: "Limit".into(),
                    fields: vec![Value::U8(7), Value::Bool(true), Value::I16(-32768)],
                }]
            } else {
                vec![]
            }
        );
        let first_call = report
            .steps
            .iter()
            .find(|row| row.site.activation == 0 && matches!(row.event, ModuleEvent::Call { .. }))
            .unwrap();
        assert!(
            matches!(&first_call.event,ModuleEvent::Call{arguments,..} if matches!(arguments.as_slice(),[ModuleArgument::Share(_),ModuleArgument::Mut(_),ModuleArgument::Take(s)] if s.id.generation()==2))
        );
        let nested = report
            .steps
            .iter()
            .find(|row| row.site.activation == 2 && matches!(row.event, ModuleEvent::Enter { .. }))
            .unwrap();
        for (_, binding, before) in &starts {
            assert_eq!(owner_at(&nested.live, binding.holder).id, before.id);
        }
        assert!(
            nested
                .live
                .iter()
                .any(|row| row.activation == 2 && row.owner.id.generation() == 2)
        );
        assert!(
            nested
                .live
                .iter()
                .any(|row| row.activation == 0 && row.owner.id.generation() == 3)
        );
        for row in &report.steps {
            if row.site.activation != 0 {
                assert!(
                    row.live
                        .iter()
                        .any(|r| r.activation == 0 && r.owner.id.generation() == 3)
                );
            }
        }
        let resumed = report
            .steps
            .iter()
            .find(|row| {
                matches!(
                    row.event,
                    ModuleEvent::Resume {
                        callee_activation: 1,
                        ..
                    }
                )
            })
            .unwrap();
        assert!(
            matches!(&resumed.event,ModuleEvent::Resume{value:ModuleResult::Owner(returned),..} if returned.id.generation()==2)
        );
        assert_eq!(resumed.live, ends[1].0.live);
        assert_eq!(
            report
                .steps
                .iter()
                .filter_map(|row| match &row.event {
                    ModuleEvent::Operation(Event::Drop { retired }) =>
                        Some(retired.id.generation()),
                    _ => None,
                })
                .collect::<Vec<_>>(),
            [2, 0, 1, 3]
        );
    }
}

#[test]
fn incomplete_or_failed_call_never_restores_or_resumes_as_ordinary() {
    let module = lower(SCALAR);
    let incomplete = run(&module, &[R::Available, R::Available]);
    assert_eq!(
        incomplete.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    assert_unique(&incomplete);
    let active = incomplete
        .steps
        .iter()
        .rfind(|row| matches!(row.event, ModuleEvent::LoanStart { .. }))
        .unwrap();
    let ModuleEvent::LoanStart { binding, before } = &active.event else {
        panic!()
    };
    assert_eq!(binding.mode, LoanMode::Exclusive);
    assert_eq!(binding.holder.activation, 2);
    assert_eq!(
        owner_at(&incomplete.live, binding.holder).initialized,
        before.initialized
    );
    assert!(!incomplete.steps.iter().any(
        |row| matches!(&row.event,ModuleEvent::LoanEnd{binding:b,..} if b==binding)
            || matches!(
                row.event,
                ModuleEvent::Resume {
                    callee_activation: 2,
                    ..
                }
            )
    ));
    let false_contract = lower(&SCALAR.replace("result==-32768", "result==32767"));
    let failure = run(&false_contract, &[R::Available, R::Available, R::Available]);
    assert!(
        matches!(failure.completion,ModuleCompletion::Postcondition{site} if site.activation==1)
    );
    assert_unique(&failure);
    assert!(matches!(
        &failure.steps.last().unwrap().event,
        ModuleEvent::Return {
            relation_holds: false,
            ..
        }
    ));
    assert!(!failure.steps.iter().any(|row| matches!(
        row.event,
        ModuleEvent::LoanEnd { .. } | ModuleEvent::Resume { .. }
    )));
    // Any insufficient fuel must preserve whole start/end bundles (no
    // partially restored aliases or ordinary Resume for unended loans).
    let mixed = lower(MIXED);
    let complete = run(&mixed, &[R::Available]);
    for fuel in 0..complete.fuel_used {
        let partial = run_module(&mixed, &[R::Available], fuel).unwrap();
        assert_unique(&partial);
        assert!(matches!(
            partial.completion,
            ModuleCompletion::Incomplete(Incomplete::Fuel)
        ));
        let starts = partial
            .steps
            .iter()
            .filter(|row| matches!(row.event, ModuleEvent::LoanStart { .. }))
            .count();
        let ends = partial
            .steps
            .iter()
            .filter(|row| matches!(row.event, ModuleEvent::LoanEnd { .. }))
            .count();
        assert!(starts == 0 || starts == 2);
        assert!(ends == 0 || ends == 2);
        assert!(ends <= starts);
        if ends == 2 {
            assert!(partial.steps.iter().any(|row| matches!(
                row.event,
                ModuleEvent::Resume {
                    callee_activation: 1,
                    ..
                }
            )));
        }
    }
}

#[test]
fn forged_mode_alias_or_forwarded_formal_rejects_before_reference_execution() {
    let module = lower(MIXED);
    for mutation in 0..3 {
        let mut bad = module.clone();
        let entry = bad.entry;
        let args = bad.functions[entry]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.ops)
            .find_map(|op| match op {
                Op::Call { args, .. } => Some(args),
                _ => None,
            })
            .unwrap();
        let CallArg::Share(first) = &args[0] else {
            panic!()
        };
        let first = *first;
        match mutation {
            0 => args[0] = CallArg::Mut(first),
            1 => args[1] = CallArg::Mut(first),
            2 => {
                let formal = bad.functions[1].params[0];
                let call = bad.functions[1]
                    .blocks
                    .iter_mut()
                    .flat_map(|b| &mut b.ops)
                    .find_map(|op| match op {
                        Op::Call { args, .. } => Some(args),
                        _ => None,
                    })
                    .unwrap();
                call[0] = CallArg::Take(formal);
            }
            _ => unreachable!(),
        }
        assert!(run_module(&bad, &[R::Available], FUEL).is_err());
    }
}

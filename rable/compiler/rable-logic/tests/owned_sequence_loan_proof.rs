use rable_logic::{
    LoanBinding, SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent,
    SequenceModuleProofError, SequenceModuleResult, SequenceOwnerSnapshot, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, LoanMode, Value};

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
#[verified] fn main()->u64 effects [Alloc]
ensures{result==0 || result==1 || result==2}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(peer);vec_drop(values);return 0;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(peer);vec_drop(values);return 99;}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let row_again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(peer);vec_drop(values);return n;
}
"#;

const MIXED: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn both(a:&Vec<Reading>, b:&mut Vec<Limit>, x:Vec<Reading>)->Vec<Reading> effects [Alloc]
ensures{proof_same_owner(result,old(x))}
ensures{proof_cap(result)==proof_cap(old(x)) && proof_prefix(result)==proof_prefix(old(x))}
{
 let n:u64=vec_len(a);
 let ready:bool=vec_try_reserve(b,1);
 return x;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let original:Vec<Reading>=vec_empty::<Reading>();
 let returned:Vec<Reading>=both(&readings,&mut limits,original);
 vec_drop(returned);vec_drop(limits);vec_drop(readings);
 return 42;
}
"#;

const NESTED: &str = r#"
#[verified] fn finish(x:Vec<i16>) effects [Alloc] ensures{true}
{vec_drop(x);return;}
#[verified] fn inspect(v:&Vec<i16>) -> u8 effects [Alloc] ensures{result==42}
{
 let temporary:Vec<i16>=vec_empty::<i16>();
 finish(temporary);
 let n:u64=vec_len(v);
 return 42;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let first:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<i16>=vec_empty::<i16>();
 let answer:u8=inspect(&first);
 vec_drop(peer);vec_drop(first);return answer;
}
"#;

fn lower(text: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(text).unwrap()).unwrap()
}

fn starts(events: &[SequenceModuleEvent]) -> Vec<(usize, LoanBinding, &SequenceOwnerSnapshot)> {
    events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| match e {
            SequenceModuleEvent::LoanStart {
                binding, before, ..
            } => Some((i, *binding, before)),
            _ => None,
        })
        .collect()
}
fn ends(events: &[SequenceModuleEvent]) -> Vec<(usize, LoanBinding, &SequenceOwnerSnapshot)> {
    events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| match e {
            SequenceModuleEvent::LoanEnd { binding, after, .. } => Some((i, *binding, after)),
            _ => None,
        })
        .collect()
}

#[test]
fn shared_and_exclusive_calls_restore_same_identity_and_exact_current_prefix_all_paths() {
    let module = lower(SCALAR);
    let proof = verify_sequence_module(&module).unwrap();
    // Complete actual paths: initial denial, helper denial, helper growth.
    assert_eq!(proof.normal_paths(), 3);
    assert_eq!(proof.bounds().peak_owners, 2);
    for row in proof.observations() {
        let responses = row
            .events
            .iter()
            .filter_map(|e| match e {
                SequenceModuleEvent::Growth { outcome, .. } => Some(*outcome),
                _ => None,
            })
            .collect::<Vec<_>>();
        let enter = starts(&row.events);
        let release = ends(&row.events);
        if responses == [SequenceGrowthOutcome::Denied] {
            assert_eq!(row.return_value, Some(Value::U64(0)));
            assert!(enter.is_empty() && release.is_empty());
            continue;
        }
        assert_eq!(responses.len(), 2);
        assert_eq!(responses[0], SequenceGrowthOutcome::Available);
        let grown = responses[1] == SequenceGrowthOutcome::Available;
        assert_eq!(
            row.return_value,
            Some(Value::U64(if grown { 2 } else { 1 }))
        );
        assert_eq!(enter.len(), 3);
        assert_eq!(release.len(), 3);
        let old = vec![Value::I16(i16::MIN)];
        let updated = if grown {
            vec![Value::I16(i16::MIN), Value::I16(i16::MAX)]
        } else {
            old.clone()
        };
        let mut previous_release = 0;
        for (i, ((start, before_binding, before), (end, after_binding, after))) in
            enter.iter().zip(&release).enumerate()
        {
            assert_eq!(before_binding, after_binding);
            assert!(*start > previous_release && *end > *start);
            previous_release = *end;
            assert_eq!(before_binding.identity, 0);
            assert_eq!(before_binding.lender.function, module.entry);
            assert_eq!(before_binding.lender.activation, 0);
            assert_eq!(before_binding.holder.activation, i + 1);
            assert_eq!(before_binding.holder.local, 0);
            assert_eq!(
                before_binding.mode,
                if i == 1 {
                    LoanMode::Exclusive
                } else {
                    LoanMode::Shared
                }
            );
            assert_eq!(before.identity, 0);
            assert_eq!(before.shape, before_binding.shape);
            assert_eq!(after.identity, before.identity);
            assert_eq!(after.shape, before.shape);
            assert_eq!(
                before.prefix,
                if i < 2 { old.clone() } else { updated.clone() }
            );
            assert_eq!(
                after.prefix,
                if i == 0 { old.clone() } else { updated.clone() }
            );
            assert_eq!(
                before.capacity,
                if i < 2 {
                    1
                } else if grown {
                    2
                } else {
                    1
                }
            );
            assert_eq!(after.capacity, if i == 0 || !grown { 1 } else { 2 });
            let SequenceModuleEvent::OwnerCall {
                site, arguments, ..
            } = &row.events[*start - 1]
            else {
                panic!("missing actual call")
            };
            let SequenceModuleEvent::LoanStart {
                site: start_site, ..
            } = &row.events[*start]
            else {
                panic!()
            };
            let SequenceModuleEvent::LoanEnd { site: end_site, .. } = &row.events[*end] else {
                panic!()
            };
            assert_eq!(site, start_site);
            assert_eq!(site, end_site);
            assert!(matches!(&arguments[0],
                SequenceModuleArgument::Share(s)|SequenceModuleArgument::Mut(s) if s==*before));
            assert!(row.events[*start+1..*end].iter().any(|e| matches!(e,
                SequenceModuleEvent::Return{site,..} if site.activation==before_binding.holder.activation)));
        }
        assert_eq!(enter[0].1.lender, enter[1].1.lender);
        assert_eq!(enter[1].1.lender, enter[2].1.lender);
    }
}

#[test]
fn mixed_nominal_loans_and_taken_owner_return_are_separate_exact_packets() {
    let module = lower(MIXED);
    let proof = verify_sequence_module(&module).unwrap();
    assert_eq!(proof.normal_paths(), 2);
    assert_eq!(proof.bounds().peak_owners, 3);
    for row in proof.observations() {
        assert_eq!(row.return_value, Some(Value::U8(42)));
        let enter = starts(&row.events);
        let release = ends(&row.events);
        assert_eq!(enter.len(), 2);
        assert_eq!(release.len(), 2);
        assert_eq!((enter[0].1.identity, enter[1].1.identity), (0, 1));
        assert_ne!(enter[0].1.shape, enter[1].1.shape);
        assert_eq!(enter[0].1.mode, LoanMode::Shared);
        assert_eq!(enter[1].1.mode, LoanMode::Exclusive);
        assert_eq!(enter[0].2, release[0].2);
        assert_eq!(enter[1].1, release[1].1);
        assert_eq!(release[1].2.prefix, Vec::<Value>::new());
        let grown = row.events.iter().any(|e| {
            matches!(
                e,
                SequenceModuleEvent::Growth {
                    outcome: SequenceGrowthOutcome::Available,
                    ..
                }
            )
        });
        assert_eq!(release[1].2.capacity, u64::from(grown));
        let owner_return=row.events.iter().position(|e|matches!(e,
            SequenceModuleEvent::Return{return_value:SequenceModuleResult::Owner(s),..} if s.identity==2)).unwrap();
        assert!(owner_return < release[0].0 && release[0].0 < release[1].0);
        let SequenceModuleEvent::OwnerCall { arguments, .. } = &row.events[0] else {
            panic!("missing mixed call")
        };
        assert!(matches!(&arguments[..],
            [SequenceModuleArgument::Share(a),SequenceModuleArgument::Mut(b),SequenceModuleArgument::Take(c)]
            if a.identity==0 && b.identity==1 && c.identity==2));
        assert_eq!(enter[0].1.holder.activation, enter[1].1.holder.activation);
    }
}

#[test]
fn nested_take_of_distinct_local_does_not_consume_held_loan() {
    let module = lower(NESTED);
    let proof = verify_sequence_module(&module).unwrap();
    assert_eq!(proof.bounds().peak_owners, 3);
    assert_eq!(proof.bounds().call_depth, 3);
    let row = &proof.observations()[0];
    assert_eq!(row.return_value, Some(Value::U8(42)));
    let enter = starts(&row.events);
    let release = ends(&row.events);
    assert_eq!(enter.len(), 1);
    assert_eq!(release.len(), 1);
    assert_eq!(enter[0].1, release[0].1);
    assert_eq!(enter[0].2, release[0].2);
    assert!(row.events[enter[0].0 + 1..release[0].0].iter().any(
        |e| matches!(e,SequenceModuleEvent::OwnerCall{callee_activation:2,arguments,..}
        if matches!(&arguments[..],[SequenceModuleArgument::Take(s)] if s.identity==2))
    ));
}

#[test]
fn actual_loan_code_and_caller_result_contracts_are_checked_not_assumed() {
    let helper_false = lower(&SCALAR.replace("ensures{result==-32768}", "ensures{result==0}"));
    assert!(matches!(verify_sequence_module(&helper_false),
        Err(SequenceModuleProofError::UnexpectedOwnerReturn{arguments,actual,..})
        if matches!(&arguments[..],[SequenceModuleArgument::Share(s)] if s.prefix==[Value::I16(i16::MIN)])
        && matches!(actual.as_ref(),SequenceModuleResult::Copy{value:Value::I16(i16::MIN),..})));
    let caller_false = lower(&SCALAR.replace(
        "ensures{result==0 || result==1 || result==2}",
        "ensures{result==0 || result==1}",
    ));
    assert!(matches!(verify_sequence_module(&caller_false),
        Err(SequenceModuleProofError::UnexpectedReturn{actual:Some(v),..}) if *v==Value::U64(2)));
}

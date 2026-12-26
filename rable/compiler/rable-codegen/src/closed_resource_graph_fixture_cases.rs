//! Independent exercises of the reusable, private resource graph candidate.
//! The expected trace comes from actual source and role-plan references,
//! never from a helper's name or a decoded machine's reported result.
use super::check::{CheckedHistory, responses};
use super::{FUEL, prepare_graph_fixture};
use rable_logic::{
    prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
};
use rable_mir::resource_execution as ex;
use rable_mir::resource_program::{ResourceProgram, lower_source};
use rable_semantics::resource_plan_reference as role;
use rable_semantics::resource_reference::{self as source, ReserveResponse as R};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P,
    ResourceGraphEvent as MachineEvent, ResourceGraphTarget, ResourceGraphValue as Word,
    model_closed_resource_graph_elf,
};

// Deliberately different source, call graph, data, cleanup order and exit
// codes from the fixed journal. Owner-valued fresh and transferred returns,
// two identical shared actuals, mixed peer permissions, explicit zero no-op,
// direct and helper reads, and unit calls all come from actual source.
const SOURCE: &str = r#"
#[verified]
fn seed_bin() -> Vec<u8> effects [Alloc]
ensures { proof_fresh_owner(result) }
ensures { proof_len(result)==0 && proof_cap(result)==0 }
{ let v:Vec<u8>=vec_empty::<u8>(); return v; }

#[verified]
fn relay_bin(v:Vec<u8>) -> Vec<u8> effects [Alloc]
ensures { proof_same_owner(result,old(v)) }
ensures { proof_len(result)==proof_len(old(v)) && proof_cap(result)==proof_cap(old(v)) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(result,i)==proof_at(old(v),i) } }
{ let returned:Vec<u8>=v; return returned; }

#[verified]
fn request_space(v:&mut Vec<u8>,n:u64)->bool effects [Alloc]
requires { n<=64 }
ensures { proof_len(v)==proof_len(old(v)) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(v,i)==proof_at(old(v),i) } }
ensures { !(n<=proof_cap(old(v))) || result }
ensures { !result || ((n<=proof_cap(old(v)) && proof_cap(v)==proof_cap(old(v))) || (n>proof_cap(old(v)) && proof_cap(v)==n)) }
ensures { result || proof_cap(v)==proof_cap(old(v)) }
{ return vec_try_reserve(v,n); }

#[verified]
fn add_digit(v:&mut Vec<u8>,digit:u8)->bool effects [Alloc]
ensures { result==(proof_len(old(v))<proof_cap(old(v))) }
ensures { proof_cap(v)==proof_cap(old(v)) }
ensures { (result && proof_len(v)==proof_len(old(v))+1) || (!result && proof_len(v)==proof_len(old(v))) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(v,i)==proof_at(old(v),i) } }
ensures { !result || proof_at(v,proof_len(old(v)))==digit }
{ return vec_try_push(v,digit); }

#[verified]
fn read_aliases(a:&Vec<u8>,b:&Vec<u8>)->bool effects [Alloc]
requires { proof_len(a)>0 && proof_len(b)>0 }
ensures { result==(proof_len(a)==proof_len(b) && proof_at(a,0)==proof_at(b,0)) }
{
 let al:u64=vec_len(a);let bl:u64=vec_len(b);
 let av:u8=vec_at(a,0);let bv:u8=vec_at(b,0);
 return al==bl && av==bv;
}

#[verified]
fn look_only(v:&Vec<u8>) effects [Alloc] ensures {true}
{ let n:u64=vec_len(v); return; }

#[verified]
fn append_zero(v:&mut Vec<u8>,peer:&Vec<u8>)->bool effects [Alloc]
requires { proof_len(peer)==1 }
ensures { result==(proof_len(old(v))<proof_cap(old(v))) }
ensures { proof_cap(v)==proof_cap(old(v)) }
ensures { (result && proof_len(v)==proof_len(old(v))+1) || (!result && proof_len(v)==proof_len(old(v))) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(v,i)==proof_at(old(v),i) } }
ensures { !result || proof_at(v,proof_len(old(v)))==0 }
{
 let peer_len:u64=vec_len(peer);
 if peer_len==1 { return vec_try_push(v,0); }
 return false;
}

#[verified]
fn main()->u8 effects [Alloc]
ensures { result==30 || result==31 || result==32 || result==42 }
{
 let mut anchor:Vec<u8>=seed_bin();
 let mut shelf:Vec<u8>=seed_bin();
 let peer_ready:bool=request_space(&mut shelf,1);
 if peer_ready {} else {vec_drop(anchor);vec_drop(shelf);return 30;}
 let peer_pushed:bool=add_digit(&mut shelf,255);
 if peer_pushed {} else {vec_drop(anchor);vec_drop(shelf);return 99;}
 look_only(&shelf);
 let ready:bool=request_space(&mut anchor,2);
 if ready {} else {
  let peer_value:u8=vec_at(&shelf,0);let empty:u64=vec_len(&anchor);
  vec_drop(anchor);vec_drop(shelf);
  if peer_value==255 && empty==0 {return 31;} return 99;
 }
 let one:bool=add_digit(&mut anchor,17);
 let two:bool=add_digit(&mut anchor,128);
 if one && two {} else {vec_drop(anchor);vec_drop(shelf);return 99;}
 let full:bool=add_digit(&mut anchor,9);
 if full {vec_drop(anchor);vec_drop(shelf);return 99;} else {}
 let mut current:Vec<u8>=relay_bin(anchor);
 let alias_ok:bool=read_aliases(&current,&current);
 let no_op:bool=vec_try_reserve(&mut current,0);
 if alias_ok && no_op {} else {vec_drop(current);vec_drop(shelf);return 99;}
 let grown:bool=request_space(&mut current,3);
 if grown {
  let appended:bool=append_zero(&mut current,&shelf);
  if appended {} else {vec_drop(current);vec_drop(shelf);return 99;}
  let count:u64=vec_len(&current);let first:u8=vec_at(&current,0);
  let second:u8=vec_at(&current,1);let last:u8=vec_at(&current,2);
  let peer:u8=vec_at(&shelf,0);
  vec_drop(current);vec_drop(shelf);
  if count==3 && first==17 && second==128 && last==0 && peer==255 {return 42;}
  return 99;
 } else {
  let count:u64=vec_len(&current);let first:u8=vec_at(&current,0);
  let second:u8=vec_at(&current,1);let peer:u8=vec_at(&shelf,0);
  vec_drop(current);vec_drop(shelf);
  if count==2 && first==17 && second==128 && peer==255 {return 32;}
  return 99;
 }
}
"#;

fn lower(text: &str) -> ResourceProgram {
    lower_source(&rable_syntax::parse(text).unwrap()).unwrap()
}

fn compare(history: &CheckedHistory, schedule: &[A]) -> u8 {
    let choices = responses(schedule);
    let expected = if choices[0] == R::Denied {
        30
    } else if choices[1] == R::Denied {
        31
    } else if choices[2] == R::Denied {
        32
    } else {
        42
    };
    let consumed = match expected {
        30 => 1,
        31 => 2,
        _ => 3,
    };
    assert_eq!(history.result, expected);
    assert_eq!(history.consumed, consumed);

    // Independent literal checks constrain the source reference as well as
    // the machine comparison. First two created logical identities are the
    // peer/anchor roles; the transfer returns the same first owner, not a
    // fresh equal-byte owner. Cleanup order is fixed by source.
    assert_eq!(history.retired, [1, 2]);
    let returned: Vec<_> = history.accepted.iter().map(|(_, _, id)| *id).collect();
    assert_eq!(
        returned,
        if expected == 30 || expected == 31 {
            vec![1, 2]
        } else {
            vec![1, 2, 1]
        }
    );
    if history.accepted.len() == 3 {
        assert_ne!(history.accepted[0].1, history.accepted[2].1);
    }
    let drops: Vec<_> = history
        .events
        .iter()
        .filter_map(|e| match e {
            MachineEvent::Primitive {
                operation: P::Release,
                owner,
                before,
                ..
            } => Some(before.iter().find(|s| s.id == *owner).unwrap().clone()),
            _ => None,
        })
        .collect();
    let (a, b) = match expected {
        30 => (vec![], vec![]),
        31 => (vec![], vec![255]),
        32 => (vec![17, 128], vec![255]),
        42 => (vec![17, 128, 0], vec![255]),
        _ => unreachable!(),
    };
    assert_eq!(drops[0].bytes, a);
    assert_eq!(drops[1].bytes, b);
    let reads: Vec<_> = history
        .events
        .iter()
        .filter_map(|e| match e {
            MachineEvent::Primitive {
                operation: P::Read,
                result,
                ..
            } => Some(*result),
            _ => None,
        })
        .collect();
    if expected != 30 {
        assert!(reads.contains(&255));
    }
    if expected == 32 || expected == 42 {
        assert!(reads.contains(&17) && reads.contains(&128));
        assert!(history.events.iter().any(|e|matches!(e,MachineEvent::Enter{arguments,..} if arguments==&[Word::Shared(1),Word::Shared(1)])));
        assert!(history.events.iter().any(|e| matches!(
            e,
            MachineEvent::Return {
                result: Word::Unit,
                ..
            }
        )));
    }
    if expected == 42 {
        assert!(reads.contains(&0));
        assert!(history.events.iter().any(|e|matches!(e,MachineEvent::Enter{arguments,..} if arguments==&[Word::Exclusive(1),Word::Shared(2)])));
    }
    expected
}

#[test]
fn independent_resource_graph_all_schedules_match_source_role_and_decoded_traces() {
    let program = lower(SOURCE);
    let proof = verify_resource_program(&program).unwrap();
    let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&prepared).unwrap();
    assert_eq!(graph.entry_bound().positive_reserve_sites, 3);
    let fixture = prepare_graph_fixture(&graph).unwrap();
    let histories = super::check::all_histories(&fixture).unwrap();
    let mut results = Vec::new();
    for mask in 0u8..8 {
        let schedule = [4, 2, 1].map(|bit| {
            if mask & bit == 0 {
                A::Denied
            } else {
                A::Available
            }
        });
        results.push(compare(&histories[usize::from(mask)], &schedule));
    }
    assert_eq!(results, [30, 30, 30, 30, 31, 31, 32, 42]);
    let short = super::check::check_history(&fixture, &[A::Denied]).unwrap();
    assert_eq!(compare(&short, &[A::Denied]), 30);
}

#[test]
fn private_graph_rejects_missing_excess_responses_and_mismatched_call_bindings() {
    let program = lower(SOURCE);
    let proof = verify_resource_program(&program).unwrap();
    let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&prepared).unwrap();
    let plan = prepared.verified_plan().plan();
    let mut fixture = prepare_graph_fixture(&graph).unwrap();
    for schedule in [
        &[][..],
        &[A::Available][..],
        &[A::Available, A::Available][..],
    ] {
        let choices = responses(schedule);
        let source = source::run_detailed(&program, &choices, 65_536).unwrap();
        let role = role::run(plan, &choices, 65_536).unwrap();
        assert_eq!(
            source.report.completion,
            source::Completion::Incomplete(source::Incomplete::MissingReserveResponse)
        );
        assert_eq!(
            role.completion,
            role::Completion::Incomplete(role::Incomplete::MissingReserveResponse)
        );
        assert_eq!(source.report.reserves_consumed, schedule.len());
        assert_eq!(role.reserves_consumed, schedule.len());
        assert!(super::check::check_history(&fixture, schedule).is_err());
        assert!(
            fixture
                .observe(schedule)
                .unwrap_err()
                .contains("allocation schedule exhausted")
        );
    }
    assert!(super::check::check_history(&fixture, &[A::Available; 4]).is_err());
    assert!(
        fixture
            .observe(&[A::Available; 4])
            .unwrap_err()
            .contains("budget exceeded")
    );
    // Choose the actual mixed exclusive/shared formal signature, not a
    // helper name. Confirm its normal call is observed before swapping the
    // two bound argument descriptors on a copy of the exact relative frame.
    let callee = plan
        .frames()
        .iter()
        .position(|frame| {
            matches!(
                frame.params.as_slice(),
                [ex::Parameter::Mut(_), ex::Parameter::Share(_)]
            )
        })
        .unwrap();
    let normal = fixture.observe(&[A::Available; 3]).unwrap();
    assert!(normal.events.iter().any(|e|matches!(e,MachineEvent::Enter{function,arguments,..} if usize::from(*function)==callee&&arguments==&[Word::Exclusive(1),Word::Shared(2)])));
    let mut frames = fixture.frames.clone();
    let mut targets = frames
        .iter_mut()
        .flat_map(|frame| &mut frame.calls)
        .filter(|site| site.target == ResourceGraphTarget::Function(callee.try_into().unwrap()));
    let site = targets.next().unwrap();
    assert!(targets.next().is_none());
    assert_eq!(site.arguments.len(), 2);
    site.arguments.swap(0, 1);
    let error = model_closed_resource_graph_elf(
        &fixture.bytes,
        FUEL,
        fixture.entry,
        &frames,
        &[A::Available; 3],
    )
    .unwrap_err();
    assert!(
        error.contains("actual/formal call argument mismatch"),
        "unexpected altered binding error: {error}"
    );
    fixture.frames = frames;
    assert!(super::check::check_history(&fixture, &[A::Available; 3]).is_err());
}

// A second closed graph, independent of the two-owner transfer fixture:
// one owner, one allocation choice, two calls to the same shared reader,
// status 255 as an ordinary source value and no returned-owner packet.
const SINGLE_OWNER_SOURCE: &str = r#"
#[verified]
fn read_digit(v:&Vec<u8>)->u8 effects [Alloc]
requires { proof_len(v)==1 }
ensures { result==proof_at(v,0) }
{
 let count:u64=vec_len(v);
 let val:u8=vec_at(v,0);
 if count==1 { return val; }
 return 0;
}
#[verified]
fn main()->u8 effects [Alloc]
ensures { result==11 || result==255 }
{
 let mut digits:Vec<u8>=vec_empty::<u8>();
 let ok:bool=vec_try_reserve(&mut digits,1);
 if ok {} else { vec_drop(digits); return 11; }
 let stored:bool=vec_try_push(&mut digits,255);
 if stored {} else { vec_drop(digits); return 99; }
 let first:u8=read_digit(&digits);
 let second:u8=read_digit(&digits);
 vec_drop(digits);
 if first==second { return first; }
 return 99;
}
"#;

#[test]
fn checked_histories_cover_single_owner_repeated_reader_and_status255() {
    let program = lower(SINGLE_OWNER_SOURCE);
    let proof = verify_resource_program(&program).unwrap();
    let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&prepared).unwrap();
    assert_eq!(graph.entry_bound().positive_reserve_sites, 1);
    let fixture = prepare_graph_fixture(&graph).unwrap();
    let histories = super::check::all_histories(&fixture).unwrap();
    assert_single_owner_histories(&histories);
    assert!(super::check::check_history(&fixture, &[]).is_err());
    assert!(super::check::check_history(&fixture, &[A::Available; 2]).is_err());
    assert!(
        fixture
            .observe(&[A::Available; 2])
            .unwrap_err()
            .contains("budget exceeded")
    );
    // The raw global model deliberately allows an unused response suffix
    // within its own limit. The sealed fixture must impose its exact K=1.
    let raw = model_closed_resource_graph_elf(
        &fixture.bytes,
        FUEL,
        fixture.entry,
        &fixture.frames,
        &[A::Available; 2],
    )
    .unwrap();
    assert_eq!(
        (
            raw.elf.exit,
            raw.allocations_consumed,
            raw.unused_allocations
        ),
        (255, 1, 1)
    );
}

fn assert_single_owner_histories(histories: &[CheckedHistory]) {
    assert_eq!(histories.len(), 2);
    assert_eq!(
        histories.iter().map(|h| h.result).collect::<Vec<_>>(),
        [11, 255]
    );
    assert!(
        histories
            .iter()
            .all(|h| h.consumed == 1 && h.retired == [1] && h.accepted.is_empty())
    );
    let reads: Vec<_> = histories[1]
        .events
        .iter()
        .filter_map(|event| match event {
            MachineEvent::Primitive {
                operation: P::Read,
                result,
                ..
            } => Some(*result),
            _ => None,
        })
        .collect();
    assert_eq!(reads, [255, 255]);
    assert_eq!(histories[1].events.iter().filter(|event|matches!(event,MachineEvent::Enter{arguments,..} if arguments==&[Word::Shared(1)])).count(),2);
}

#[path = "closed_resource_graph_fixture_native.rs"]
mod native;

#[test]
fn public_closed_resource_build_refuses_existing_and_dangling_output_before_linking() {
    let source = lower(SINGLE_OWNER_SOURCE);
    let proof = verify_resource_program(&source).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let existing = directory.path().join("existing");
    std::fs::write(&existing, b"existing resource output").unwrap();
    let dangling = directory.path().join("dangling");
    let absent = directory.path().join("absent");
    std::os::unix::fs::symlink(&absent, &dangling).unwrap();
    for path in [&existing, &dangling] {
        assert!(
            super::build_closed_resource_elf(&proof, path)
                .unwrap_err()
                .contains("output already exists")
        );
    }
    assert_eq!(
        std::fs::read(&existing).unwrap(),
        b"existing resource output"
    );
    assert_eq!(std::fs::read_link(&dangling).unwrap(), absent);
    assert!(!absent.exists());
    assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 2);
}

// Deliberate controlled native-gate test. Unlike the model-only fixture
// tests above, the public build includes its one checked ordinary process.
#[test]
fn public_closed_resource_build_publishes_only_after_full_model_and_ordinary_gate() {
    let directory = tempfile::tempdir().unwrap();
    for (name, source, width, codes, expected) in [
        ("transfer", SOURCE, 3, &[30, 31, 32, 42][..], 42),
        ("reader", SINGLE_OWNER_SOURCE, 1, &[11, 255][..], 255),
    ] {
        let source = lower(source);
        let proof = verify_resource_program(&source).unwrap();
        let path = directory.path().join(name);
        let report = super::build_closed_resource_elf(&proof, &path).unwrap();
        assert_eq!(report.max_positive_reserve_sites, width);
        assert_eq!(report.modeled_histories, 1usize << width);
        assert_eq!(report.modeled_exit_codes, codes);
        assert_eq!(report.native_exit, expected);
        assert!(report.modeled_events >= report.modeled_histories);
        assert!(report.modeled_retired_owners >= report.modeled_histories);
        assert!(report.modeled_allocation_responses >= report.modeled_histories);
        let bytes = super::super::read_fixture_image(&path).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        // Publication of an existing destination cannot silently relink or
        // replace it, regardless of the proof supplied.
        assert!(
            super::build_closed_resource_elf(&proof, &path)
                .unwrap_err()
                .contains("output already exists")
        );
        assert_eq!(super::super::read_fixture_image(&path).unwrap(), bytes);
    }
    assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 2);
}

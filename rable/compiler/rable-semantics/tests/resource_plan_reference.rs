//! Independent differential observations of source ResourceProgram and
//! lowered role-plan execution. No external operation or proof admission.
use rable_mir::resource_execution::{self as plan, ExecutionPlan};
use rable_mir::resource_program::{ResourceProgram, lower_source};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_descriptors::{Binding, DescriptorId, Loan, Place, Role, Snapshot};
use rable_semantics::resource_plan_reference as actual;
use rable_semantics::resource_reference::{self as reference, Identity, ReserveResponse as R};
use std::collections::BTreeMap;

const JOURNAL: &str =
    include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");
const ALIASES: &str = r#"
#[verified]
fn make() -> Vec<u8> effects [Alloc]
ensures { proof_fresh_owner(result) }
{
    let v: Vec<u8> = vec_empty::<u8>();
    return v;
}

#[verified]
fn nested_make() -> Vec<u8> effects [Alloc]
ensures { proof_fresh_owner(result) }
{
    let v: Vec<u8> = make();
    return v;
}

#[verified]
fn keep(v: Vec<u8>) -> Vec<u8> effects [Alloc]
ensures { proof_same_owner(result,old(v)) }
{
    let extra: Vec<u8> = make();
    vec_drop(extra);
    return v;
}

#[verified]
fn more(v: &mut Vec<u8>) -> bool effects [Alloc]
ensures { proof_len(v) >= proof_len(old(v)) }
ensures { proof_cap(v) >= proof_cap(old(v)) }
{
    let grown: bool = vec_try_reserve(v, 2);
    return vec_try_push(v, 255);
}

#[verified]
fn both(a: &Vec<u8>, b: &Vec<u8>) -> u64 effects [Alloc]
ensures { result == proof_len(a) + proof_len(b) }
{
    let al: u64 = vec_len(a);
    let bl: u64 = vec_len(b);
    return al + bl;
}

#[verified]
fn main() -> u64 effects [Alloc]
ensures { result <= 4 }
{
    let first: Vec<u8> = make();
    let second: Vec<u8> = make();
    let v: Vec<u8> = nested_make();
    let mut current: Vec<u8> = keep(v);
    let noop: bool = vec_try_reserve(&mut current, 0);
    let before: bool = vec_try_reserve(&mut current, 1);
    let pushed: bool = vec_try_push(&mut current, 0);
    let after: bool = more(&mut current);
    let total: u64 = both(&current, &current);
    vec_drop(current);
    vec_drop(first);
    vec_drop(second);
    return total;
}
"#;

fn lower(source: &str) -> ResourceProgram {
    lower_source(&rable_syntax::parse(source).unwrap()).unwrap()
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Buffer {
    id: usize,
    capacity: u64,
    bytes: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Argument {
    Scalar(Value),
    Take(Buffer),
    Borrow(bool, Buffer),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ResultValue {
    Scalar(Value),
    Owner(Buffer),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Event {
    Enter(u64, usize, Vec<Argument>),
    Empty(Buffer),
    Move(u64, usize, usize, usize),
    Reserve(u64, Option<R>, Buffer, Buffer, bool),
    Push(u8, Buffer, Buffer, bool),
    Drop(Buffer),
    Return(u64, usize, ResultValue, Vec<Buffer>),
}

fn expected_events(events: &[reference::Event]) -> Vec<Event> {
    use reference::Event as E;
    let mut ids = BTreeMap::<Identity, usize>::new();
    fn snap(ids: &BTreeMap<Identity, usize>, s: &reference::BufferSnapshot) -> Buffer {
        Buffer {
            id: ids[&s.id],
            capacity: s.capacity,
            bytes: s.bytes.clone(),
        }
    }
    events
        .iter()
        .map(|event| match event {
            E::Enter {
                activation,
                function,
                arguments,
            } => {
                let args = arguments
                    .iter()
                    .map(|a| match a {
                        reference::Argument::Scalar(v) => Argument::Scalar(*v),
                        reference::Argument::Take(s) => Argument::Take(snap(&ids, s)),
                        reference::Argument::Borrow(mode, s) => Argument::Borrow(
                            *mode == reference::Permission::Exclusive,
                            snap(&ids, s),
                        ),
                    })
                    .collect();
                Event::Enter(*activation, *function, args)
            }
            E::Empty(s) => {
                let serial = ids.len();
                assert!(ids.insert(s.id, serial).is_none());
                Event::Empty(snap(&ids, s))
            }
            E::Move {
                activation,
                source,
                dest,
                id,
            } => Event::Move(*activation, *source, *dest, ids[id]),
            E::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => Event::Reserve(
                *target,
                *response,
                snap(&ids, before),
                snap(&ids, after),
                *success,
            ),
            E::Push {
                byte,
                before,
                after,
                success,
            } => Event::Push(*byte, snap(&ids, before), snap(&ids, after), *success),
            E::Drop(s) => Event::Drop(snap(&ids, s)),
            E::Return {
                activation,
                function,
                result,
                borrowed,
            } => {
                let result = match result {
                    reference::ReturnValue::Scalar(v) => ResultValue::Scalar(*v),
                    reference::ReturnValue::Owner(s) => ResultValue::Owner(snap(&ids, s)),
                };
                Event::Return(
                    *activation,
                    *function,
                    result,
                    borrowed.iter().map(|s| snap(&ids, s)).collect(),
                )
            }
        })
        .collect()
}

fn actual_events(events: &[actual::Event]) -> Vec<Event> {
    use actual::Event as E;
    let mut ids = BTreeMap::<DescriptorId, usize>::new();
    fn snap(ids: &BTreeMap<DescriptorId, usize>, s: &Snapshot) -> Buffer {
        Buffer {
            id: ids[&s.id],
            capacity: s.capacity,
            bytes: s.bytes.clone(),
        }
    }
    events
        .iter()
        .filter_map(|event| {
            Some(match event {
                E::Enter {
                    activation,
                    function,
                    arguments,
                    ..
                } => {
                    let args = arguments
                        .iter()
                        .map(|a| match a {
                            actual::Argument::Scalar(v) => Argument::Scalar(*v),
                            actual::Argument::Take(s) => Argument::Take(snap(&ids, s)),
                            actual::Argument::Borrow(mode, s) => {
                                Argument::Borrow(*mode == Role::Exclusive, snap(&ids, s))
                            }
                        })
                        .collect();
                    Event::Enter(*activation, *function, args)
                }
                E::Empty(s) => {
                    let serial = ids.len();
                    assert!(ids.insert(s.id, serial).is_none());
                    Event::Empty(snap(&ids, s))
                }
                E::Move {
                    activation,
                    source,
                    dest,
                    id,
                } => Event::Move(*activation, *source, *dest, ids[id]),
                E::Reserve {
                    target,
                    response,
                    before,
                    after,
                    success,
                } => Event::Reserve(
                    *target,
                    *response,
                    snap(&ids, before),
                    snap(&ids, after),
                    *success,
                ),
                E::Push {
                    byte,
                    before,
                    after,
                    success,
                } => Event::Push(*byte, snap(&ids, before), snap(&ids, after), *success),
                E::Drop(s) => Event::Drop(snap(&ids, s)),
                E::Return {
                    activation,
                    function,
                    result,
                    borrowed,
                    ..
                } => {
                    let result = match result {
                        actual::ReturnValue::Scalar(v) => ResultValue::Scalar(*v),
                        actual::ReturnValue::Owner(s) => ResultValue::Owner(snap(&ids, s)),
                    };
                    Event::Return(
                        *activation,
                        *function,
                        result,
                        borrowed.iter().map(|s| snap(&ids, s)).collect(),
                    )
                }
                // The separate explicit packet observation is checked below. It
                // has no direct event in the original high-level evaluator.
                E::AcceptReturn { .. } => return None,
            })
        })
        .collect()
}

fn boundary_states(plan: &ExecutionPlan, events: &[actual::Event]) {
    let mut pending = BTreeMap::<u64, Snapshot>::new();
    let mut stack = Vec::new();
    for event in events {
        match event {
            actual::Event::Enter {
                activation,
                function,
                arguments,
                state,
            } => {
                stack.push(*activation);
                let params = &plan.frames()[*function].params;
                assert_eq!(params.len(), arguments.len());
                for (param, arg) in params.iter().zip(arguments) {
                    let (before, local, mode) = match (param, arg) {
                        (plan::Parameter::Scalar { .. }, actual::Argument::Scalar(_)) => continue,
                        (plan::Parameter::Take(slot), actual::Argument::Take(s)) => {
                            (s, slot.index(), None)
                        }
                        (
                            plan::Parameter::Share(slot),
                            actual::Argument::Borrow(Role::Shared, s),
                        ) => (s, slot.index(), Some(Role::Shared)),
                        (
                            plan::Parameter::Mut(slot),
                            actual::Argument::Borrow(Role::Exclusive, s),
                        ) => (s, slot.index(), Some(Role::Exclusive)),
                        x => panic!("bad call binding {x:?}"),
                    };
                    let after = state.iter().find(|s| s.id == before.id).unwrap();
                    assert_eq!(before.capacity, after.capacity);
                    assert_eq!(before.bytes, after.bytes);
                    let place = Place {
                        frame: *activation,
                        local,
                    };
                    match mode {
                        None => {
                            assert_eq!(after.binding, Binding::Local(place));
                            assert!(after.loans.is_empty());
                        }
                        Some(role) => {
                            assert_eq!(after.binding, before.binding);
                            assert!(after.loans.contains(&Loan {
                                borrower: place,
                                role
                            }));
                        }
                    }
                }
            }
            actual::Event::Return {
                activation,
                result,
                borrowed,
                state,
                ..
            } => {
                assert_eq!(stack.pop(), Some(*activation));
                for s in state {
                    assert!(
                        !matches!(s.binding,Binding::Local(place) if place.frame == *activation)
                    );
                    assert!(s.loans.iter().all(|l| l.borrower.frame != *activation));
                }
                for b in borrowed {
                    let after = state.iter().find(|s| s.id == b.id).unwrap();
                    assert_eq!(after.binding, b.binding);
                    assert_eq!(after.capacity, b.capacity);
                    assert_eq!(after.bytes, b.bytes);
                }
                let packets: Vec<_> = state
                    .iter()
                    .filter(|s| s.binding == Binding::Returning(*activation))
                    .collect();
                match result {
                    actual::ReturnValue::Scalar(_) => assert!(packets.is_empty()),
                    actual::ReturnValue::Owner(s) => {
                        assert_eq!(packets.len(), 1);
                        let packet = packets[0];
                        assert_eq!(packet.id, s.id);
                        assert_eq!(packet.capacity, s.capacity);
                        assert_eq!(packet.bytes, s.bytes);
                        assert!(packet.loans.is_empty());
                        assert!(pending.insert(*activation, packet.clone()).is_none());
                    }
                }
            }
            actual::Event::AcceptReturn {
                activation,
                destination,
                owner,
            } => {
                assert_eq!(stack.last(), Some(&destination.frame));
                let packet = pending.remove(activation).unwrap();
                assert_eq!(packet.id, owner.id);
                assert_eq!(packet.capacity, owner.capacity);
                assert_eq!(packet.bytes, owner.bytes);
                assert_eq!(owner.binding, Binding::Local(*destination));
            }
            _ => {}
        }
    }
    assert!(pending.is_empty());
    assert!(stack.is_empty());
}

fn compare(program: &ResourceProgram, schedule: &[R]) -> actual::Report {
    let plan = plan::lower(program).unwrap();
    let expected = reference::run(program, schedule, 65_536).unwrap();
    let got = actual::run(&plan, schedule, 65_536).unwrap();
    let reference::Completion::Returned(v) = expected.completion else {
        panic!("{expected:?}");
    };
    assert_eq!(got.completion, actual::Completion::Returned(v));
    assert_eq!(got.reserves_consumed, expected.reserves_consumed);
    assert_eq!(got.peak_capacity, expected.peak_capacity);
    assert_eq!(got.peak_owners, expected.peak_owners);
    assert!(got.live.is_empty() && expected.live.is_empty());
    assert_eq!(
        actual_events(&got.events),
        expected_events(&expected.events)
    );
    assert!(got.peak_depth <= plan.bounds()[plan.entry()].depth);
    assert!(got.executed_work <= plan.bounds()[plan.entry()].work);
    boundary_states(&plan, &got.events);
    got
}

#[test]
fn journal_all_eight_schedules_match_precise_reference() {
    let p = lower(JOURNAL);
    for a in [R::Available, R::Denied] {
        for b in [R::Available, R::Denied] {
            for c in [R::Available, R::Denied] {
                compare(&p, &[a, b, c]);
            }
        }
    }
}

#[test]
fn nested_fresh_transfer_shared_aliases_and_four_live_owners() {
    let p = lower(ALIASES);
    for a in [R::Available, R::Denied] {
        for b in [R::Available, R::Denied] {
            let report = compare(&p, &[a, b]);
            assert_eq!(report.peak_owners, 4);
            assert_eq!(report.reserves_consumed, 2);
            // The identical shared aliases must not duplicate an owner.
            assert!(
                report
                    .events
                    .iter()
                    .any(|e| matches!(e,actual::Event::Enter {
                arguments,state,..
            } if matches!(&arguments[..],
                [actual::Argument::Borrow(Role::Shared,x),actual::Argument::Borrow(Role::Shared,y)]
                if x.id==y.id && state.iter().any(|s|s.id == x.id && s.loans.len()==2))))
            );
        }
    }
}

#[test]
fn incomplete_or_invalid_scalar_or_prefix_never_returns() {
    let p = lower(ALIASES);
    let plan = plan::lower(&p).unwrap();
    let incomplete = actual::run(&plan, &[R::Available], 65_536).unwrap();
    assert_eq!(
        incomplete.completion,
        actual::Completion::Incomplete(actual::Incomplete::MissingReserveResponse)
    );
    assert_eq!(incomplete.reserves_consumed, 1);
    assert_eq!(
        actual::run(&plan, &[], 0).unwrap().completion,
        actual::Completion::Incomplete(actual::Incomplete::Fuel)
    );
    let out_of_profile = lower(&ALIASES.replace("vec_try_reserve(v, 2)", "vec_try_reserve(v, 65)"));
    let out_of_profile = actual::run(
        &plan::lower(&out_of_profile).unwrap(),
        &[R::Available, R::Denied],
        65_536,
    )
    .unwrap();
    assert_eq!(
        out_of_profile.completion,
        actual::Completion::Incomplete(actual::Incomplete::OutsideProfile)
    );
    assert_eq!(out_of_profile.reserves_consumed, 1);

    let invalid = lower(
        r#"
#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 }
{
    let v: Vec<u8> = vec_empty::<u8>();
    let b: u8 = vec_at(&v, 0);
    vec_drop(v);
    return b;
}
"#,
    );
    let invalid = actual::run(&plan::lower(&invalid).unwrap(), &[], 65_536).unwrap();
    assert_eq!(
        invalid.completion,
        actual::Completion::Fault(actual::Fault::Descriptor(
            rable_semantics::resource_descriptors::Error::IndexOutsidePrefix
        ))
    );
    let overflow = lower(
        r#"
#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 }
{
    let a: u8 = 255;
    let b: u8 = a + 1;
    return b;
}
"#,
    );
    let overflow = actual::run(&plan::lower(&overflow).unwrap(), &[], 65_536).unwrap();
    assert_eq!(
        overflow.completion,
        actual::Completion::Fault(actual::Fault::Arithmetic)
    );
}

#[test]
fn mixed_packet_retires_first_take_and_returns_second_without_changing_shared_peer() {
    let source = r#"
#[verified] fn make() -> Vec<u8> effects [Alloc]
ensures { proof_fresh_owner(result) }
ensures { proof_len(result)==0 && proof_cap(result)==0 }
{let v:Vec<u8>=vec_empty::<u8>();return v;}
#[verified] fn select(a:Vec<u8>,b:Vec<u8>,s:&Vec<u8>,t:&Vec<u8>,m:&mut Vec<u8>)->Vec<u8> effects [Alloc]
ensures { proof_same_owner(result,old(b)) }
ensures { proof_len(result)==proof_len(old(b)) }
ensures { proof_len(s)==proof_len(old(s)) && proof_len(t)==proof_len(old(t)) }
{
 vec_drop(a);
 let scratch:Vec<u8>=make();
 vec_drop(scratch);
 let grown:bool=vec_try_reserve(m,1);
 let pushed:bool=vec_try_push(m,99);
 let l:u64=vec_len(s);
 let n:u64=vec_len(t);
 return b;
}
#[verified] fn main()->u64 effects [Alloc] ensures {result<=2}
{
 let a:Vec<u8>=make();
 let mut b:Vec<u8>=make();
 let cap:bool=vec_try_reserve(&mut b,1);
 let ok:bool=vec_try_push(&mut b,7);
 let s:Vec<u8>=make();
 let mut m:Vec<u8>=make();
 let chosen:Vec<u8>=select(a,b,&s,&s,&mut m);
 let len_b:u64=vec_len(&chosen);
 let len_m:u64=vec_len(&m);
 vec_drop(chosen);
 vec_drop(s);
 vec_drop(m);
 return len_b+len_m;
}
"#;
    let p = lower(source);
    for a in [R::Available, R::Denied] {
        for b in [R::Available, R::Denied] {
            let got = compare(&p, &[a, b]);
            let (activation, first, second, shared, mutated) = got
                .events
                .iter()
                .find_map(|e| match e {
                    actual::Event::Enter {
                        activation,
                        function: 1,
                        arguments,
                        ..
                    } => {
                        let [
                            actual::Argument::Take(first),
                            actual::Argument::Take(second),
                            actual::Argument::Borrow(Role::Shared, s),
                            actual::Argument::Borrow(Role::Shared, t),
                            actual::Argument::Borrow(Role::Exclusive, m),
                        ] = arguments.as_slice()
                        else {
                            panic!("wrong packet")
                        };
                        assert_eq!(s.id, t.id);
                        Some((*activation, first, second, s, m))
                    }
                    _ => None,
                })
                .unwrap();
            assert_ne!(first.id, second.id);
            assert_ne!(shared.id, mutated.id);
            let accepted = got
                .events
                .iter()
                .find_map(|e| match e {
                    actual::Event::AcceptReturn {
                        activation: frame,
                        owner,
                        ..
                    } if *frame == activation => Some(owner),
                    _ => None,
                })
                .unwrap();
            assert_eq!(accepted.id, second.id);
            assert_eq!(
                (accepted.capacity, accepted.bytes.as_slice()),
                if a == R::Available {
                    (1, &[7][..])
                } else {
                    (0, &[][..])
                }
            );
            assert!(
                got.events
                    .iter()
                    .any(|e| matches!(e,actual::Event::Drop(s) if s.id==first.id))
            );
            let exit = got
                .events
                .iter()
                .find_map(|e| match e {
                    actual::Event::Return {
                        activation: frame,
                        state,
                        ..
                    } if *frame == activation => Some(state),
                    _ => None,
                })
                .unwrap();
            assert!(exit.iter().all(|s| s.id != first.id));
            let peer = exit.iter().find(|s| s.id == shared.id).unwrap();
            assert_eq!(
                (peer.capacity, peer.bytes.as_slice()),
                (shared.capacity, shared.bytes.as_slice())
            );
            assert!(peer.loans.is_empty());
            let m = exit.iter().find(|s| s.id == mutated.id).unwrap();
            assert_eq!(
                (m.capacity, m.bytes.as_slice()),
                if b == R::Available {
                    (1, &[99][..])
                } else {
                    (0, &[][..])
                }
            );
            assert!(m.loans.is_empty());
            assert_eq!(got.peak_owners, 4);
            assert_eq!(got.reserves_consumed, 2);
        }
    }
}

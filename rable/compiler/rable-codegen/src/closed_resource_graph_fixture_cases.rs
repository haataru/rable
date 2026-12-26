//! Independent exercises of the reusable, private resource graph candidate.
//! The expected trace comes from actual source and role-plan references,
//! never from a helper's name or a decoded machine's reported result.
use super::{FUEL, prepare_graph_fixture};
use rable_logic::{
    prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
};
use rable_mir::resource_execution::{self as ex, ExecutionPlan};
use rable_mir::resource_program::{self as rp, ResourceOp, ResourceProgram, lower_source};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_descriptors::{self as descriptors, Binding, DescriptorId};
use rable_semantics::resource_plan_reference as role;
use rable_semantics::resource_reference::{
    self as source, Argument, BufferSnapshot, Event, Identity, Permission, ReserveResponse as R,
    ReturnValue, StorageRead, StorageReadEvent, StorageReadRole,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P,
    ResourceFixtureSnapshot as Snapshot, ResourceGraphEvent as MachineEvent,
    ResourceGraphObservation, ResourceGraphTarget, ResourceGraphValue as Word,
    model_closed_resource_graph_elf,
};
use std::collections::BTreeMap;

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

fn scalar(value: Value) -> Word {
    match value {
        Value::Unit => Word::Unit,
        Value::U64(v) => Word::Scalar(v),
        Value::U8(v) => Word::Scalar(u64::from(v)),
        Value::Bool(v) => Word::Scalar(u64::from(v)),
    }
}

fn responses(schedule: &[A]) -> Vec<R> {
    schedule
        .iter()
        .map(|a| match a {
            A::Available => R::Available,
            A::Denied => R::Denied,
        })
        .collect()
}

#[derive(Clone, Debug)]
struct Invocation {
    activation: u64,
    function: u16,
    arguments: Vec<Word>,
    fresh_from: u64,
}

struct Projection<I: Ord> {
    identities: BTreeMap<I, u64>,
    live: BTreeMap<u64, Snapshot>,
    stack: Vec<Invocation>,
    retired: Vec<u64>,
    events: Vec<MachineEvent>,
}

impl<I: Ord + Copy> Projection<I> {
    fn new() -> Self {
        Self {
            identities: BTreeMap::new(),
            live: BTreeMap::new(),
            stack: vec![],
            retired: vec![],
            events: vec![],
        }
    }
    fn current(&self) -> Vec<Snapshot> {
        self.live.values().cloned().collect()
    }
    fn snap(&self, id: I, capacity: u64, bytes: &[u8]) -> Snapshot {
        Snapshot {
            id: self.identities[&id],
            capacity,
            bytes: bytes.to_vec(),
        }
    }
    fn check(&self, id: I, capacity: u64, bytes: &[u8]) -> u64 {
        let s = self.snap(id, capacity, bytes);
        assert_eq!(self.live[&s.id], s);
        s.id
    }
    fn primitive(
        &mut self,
        operation: P,
        owner: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<Snapshot>,
    ) {
        self.events.push(MachineEvent::Primitive {
            operation,
            owner,
            argument,
            result,
            before,
            after: self.current(),
        });
    }
    fn empty(&mut self, id: I, capacity: u64, bytes: &[u8]) {
        assert_eq!((capacity, bytes), (0, &[][..]));
        let before = self.current();
        let ordinal = self.identities.len() as u64 + 1;
        assert!(self.identities.insert(id, ordinal).is_none());
        let value = self.snap(id, capacity, bytes);
        assert!(self.live.insert(ordinal, value).is_none());
        self.primitive(P::New, ordinal, Some(0), ordinal as i64, before);
    }
    fn reserve(
        &mut self,
        target: u64,
        response: Option<R>,
        before: Snapshot,
        after: Snapshot,
        success: bool,
    ) {
        let id = before.id;
        assert_eq!(self.live[&id], before);
        assert_eq!(after.id, id);
        assert_eq!(after.bytes, before.bytes);
        self.primitive(P::Cap, id, None, before.capacity as i64, self.current());
        if let Some(response) = response {
            assert!(target > before.capacity);
            assert_eq!(success, response == R::Available);
            assert_eq!(
                after.capacity,
                if success { target } else { before.capacity }
            );
            let prior = self.current();
            self.live.insert(id, after);
            self.primitive(
                P::Grow,
                id,
                Some(target),
                if success { 0 } else { -7 },
                prior,
            );
        } else {
            assert!(success && target <= before.capacity);
            assert_eq!(after, before);
        }
    }
    fn push(&mut self, byte: u8, mut before: Snapshot, after: Snapshot, success: bool) {
        let id = before.id;
        assert_eq!(self.live[&id], before);
        assert_eq!(success, (before.bytes.len() as u64) < before.capacity);
        if success {
            before.bytes.push(byte);
        }
        assert_eq!(after, before);
        let prior = self.current();
        self.live.insert(id, after);
        self.primitive(
            P::Push,
            id,
            Some(u64::from(byte)),
            if success { 0 } else { -4 },
            prior,
        );
    }
    fn drop_owner(&mut self, id: I, capacity: u64, bytes: &[u8]) {
        let id = self.check(id, capacity, bytes);
        let prior = self.current();
        assert!(self.live.remove(&id).is_some());
        assert!(!self.retired.contains(&id));
        self.retired.push(id);
        self.primitive(P::Release, id, None, 0, prior);
    }
    fn enter(&mut self, activation: u64, function: usize, arguments: Vec<Word>) {
        let function = u16::try_from(function).unwrap();
        self.events.push(MachineEvent::Enter {
            activation,
            function,
            arguments: arguments.clone(),
            state: self.current(),
        });
        self.stack.push(Invocation {
            activation,
            function,
            arguments,
            fresh_from: self.identities.len() as u64 + 1,
        });
    }
    fn return_from(&mut self, activation: u64, function: usize, result: Word) -> Invocation {
        let invocation = self.stack.pop().unwrap();
        assert_eq!(
            (activation, function),
            (invocation.activation, usize::from(invocation.function))
        );
        self.events.push(MachineEvent::Return {
            activation,
            function: invocation.function,
            result,
            state: self.current(),
        });
        invocation
    }
}

fn source_snap(p: &Projection<Identity>, s: &BufferSnapshot) -> Snapshot {
    p.snap(s.id, s.capacity, &s.bytes)
}
fn source_check(p: &Projection<Identity>, s: &BufferSnapshot) -> u64 {
    p.check(s.id, s.capacity, &s.bytes)
}
fn source_argument(p: &Projection<Identity>, arg: &Argument) -> Word {
    match arg {
        Argument::Scalar(v) => scalar(*v),
        Argument::Take(s) => Word::Owner(source_check(p, s)),
        Argument::Borrow(Permission::Shared, s) => Word::Shared(source_check(p, s)),
        Argument::Borrow(Permission::Exclusive, s) => Word::Exclusive(source_check(p, s)),
    }
}

fn source_read(program: &ResourceProgram, p: &mut Projection<Identity>, read: &StorageReadEvent) {
    let active = p.stack.last().unwrap();
    assert_eq!(
        (active.activation, usize::from(active.function)),
        (read.site.activation, read.site.function)
    );
    let f = &program.functions[read.site.function];
    let expected_kind = match read.role {
        StorageReadRole::Owned => rp::LocalKind::Owner,
        StorageReadRole::Shared => rp::LocalKind::Shared,
        StorageReadRole::Exclusive => rp::LocalKind::Exclusive,
    };
    assert_eq!(f.locals[read.site.owner].kind, expected_kind);
    let id = source_check(p, &read.owner);
    match (
        &f.blocks[read.site.block].ops[read.site.instruction],
        read.operation,
    ) {
        (ResourceOp::Len { owner, dest }, StorageRead::Len { result }) => {
            assert_eq!((*owner, *dest), (read.site.owner, read.site.dest));
            assert_eq!(result, read.owner.bytes.len() as u64);
            p.primitive(P::Len, id, None, result as i64, p.current());
        }
        (ResourceOp::At { owner, dest, .. }, StorageRead::At { index, result }) => {
            assert_eq!((*owner, *dest), (read.site.owner, read.site.dest));
            assert_eq!(read.owner.bytes.get(index as usize), Some(&result));
            p.primitive(P::Read, id, Some(index), i64::from(result), p.current());
        }
        other => panic!("actual source read site differs: {other:?}"),
    }
}

fn source_projection(
    program: &ResourceProgram,
    report: &source::DetailedReport,
) -> Projection<Identity> {
    let mut p = Projection::new();
    let mut reads = report.reads.iter().peekable();
    for (index, event) in report.report.events.iter().enumerate() {
        while let Some(read) = reads.next_if(|r| r.legacy_events_before == index) {
            source_read(program, &mut p, read);
        }
        match event {
            Event::Enter {
                activation,
                function,
                arguments,
            } => {
                let args = arguments.iter().map(|a| source_argument(&p, a)).collect();
                p.enter(*activation, *function, args);
            }
            Event::Empty(s) => p.empty(s.id, s.capacity, &s.bytes),
            Event::Move { id, .. } => assert!(p.live.contains_key(&p.identities[id])),
            Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => p.reserve(
                *target,
                *response,
                source_snap(&p, before),
                source_snap(&p, after),
                *success,
            ),
            Event::Push {
                byte,
                before,
                after,
                success,
            } => p.push(
                *byte,
                source_snap(&p, before),
                source_snap(&p, after),
                *success,
            ),
            Event::Drop(s) => p.drop_owner(s.id, s.capacity, &s.bytes),
            Event::Return {
                activation,
                function,
                result,
                borrowed,
            } => {
                for s in borrowed {
                    source_check(&p, s);
                }
                let result = match result {
                    ReturnValue::Scalar(v) => scalar(*v),
                    ReturnValue::Owner(s) => Word::Owner(source_check(&p, s)),
                };
                p.return_from(*activation, *function, result);
            }
        }
    }
    while let Some(read) = reads.next_if(|r| r.legacy_events_before == report.report.events.len()) {
        source_read(program, &mut p, read);
    }
    assert!(reads.next().is_none());
    p
}

fn role_snap(p: &Projection<DescriptorId>, s: &descriptors::Snapshot) -> Snapshot {
    p.snap(s.id, s.capacity, &s.bytes)
}
fn role_check(p: &Projection<DescriptorId>, s: &descriptors::Snapshot) -> u64 {
    p.check(s.id, s.capacity, &s.bytes)
}
fn role_state(p: &Projection<DescriptorId>, state: &[descriptors::Snapshot]) -> Vec<Snapshot> {
    let mut state: Vec<_> = state.iter().map(|s| role_snap(p, s)).collect();
    state.sort_by_key(|s| s.id);
    state
}
fn role_argument(p: &Projection<DescriptorId>, arg: &role::Argument) -> Word {
    match arg {
        role::Argument::Scalar(v) => scalar(*v),
        role::Argument::Take(s) => Word::Owner(role_check(p, s)),
        role::Argument::Borrow(descriptors::Role::Shared, s) => Word::Shared(role_check(p, s)),
        role::Argument::Borrow(descriptors::Role::Exclusive, s) => {
            Word::Exclusive(role_check(p, s))
        }
    }
}

// The role-plan reference independently checks exact taken-return origin,
// suspended caller bindings and explicit acceptance of returned owners.
// It has no Len/At event stream; do not infer those events from a return or
// claim a role event that was not actually reported. Detailed *source* reads
// are compared to the full decoded-machine stream separately below.
fn role_projection(
    plan: &ExecutionPlan,
    report: &role::Report,
) -> (Projection<DescriptorId>, Vec<(u64, usize, u64)>) {
    let mut p = Projection::new();
    let mut pending: Option<(u64, usize, descriptors::Snapshot)> = None;
    let mut accepted = Vec::new();
    for event in &report.events {
        if pending.is_some() {
            assert!(matches!(event, role::Event::AcceptReturn { .. }));
        }
        match event {
            role::Event::Enter {
                activation,
                function,
                arguments,
                state,
            } => {
                assert_eq!(role_state(&p, state), p.current());
                let args = arguments.iter().map(|a| role_argument(&p, a)).collect();
                p.enter(*activation, *function, args);
            }
            role::Event::Empty(s) => p.empty(s.id, s.capacity, &s.bytes),
            role::Event::Move { id, .. } => assert!(p.live.contains_key(&p.identities[id])),
            role::Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => p.reserve(
                *target,
                *response,
                role_snap(&p, before),
                role_snap(&p, after),
                *success,
            ),
            role::Event::Push {
                byte,
                before,
                after,
                success,
            } => p.push(*byte, role_snap(&p, before), role_snap(&p, after), *success),
            role::Event::Drop(s) => p.drop_owner(s.id, s.capacity, &s.bytes),
            role::Event::Return {
                activation,
                function,
                result,
                borrowed,
                state,
            } => {
                for s in borrowed {
                    role_check(&p, s);
                }
                assert_eq!(role_state(&p, state), p.current());
                let observed = match result {
                    role::ReturnValue::Scalar(v) => scalar(*v),
                    role::ReturnValue::Owner(s) => Word::Owner(role_check(&p, s)),
                };
                let invocation = p.return_from(*activation, *function, observed);
                if let role::ReturnValue::Owner(s) = result {
                    // The role reference captures the actual returned local
                    // before begin_return; its simultaneous state snapshot
                    // contains the same descriptor in the transient packet.
                    let mut returned_slots =
                        plan.frames()[*function].blocks.iter().filter_map(|block| {
                            match &block.exit {
                                ex::Exit::Close(close) => match close.result {
                                    ex::ReturnValue::Owner { owner, .. } => Some(owner.index()),
                                    _ => None,
                                },
                                _ => None,
                            }
                        });
                    let returned_slot = returned_slots.next().unwrap();
                    assert!(returned_slots.all(|slot| slot == returned_slot));
                    assert_eq!(
                        s.binding,
                        Binding::Local(descriptors::Place {
                            frame: *activation,
                            local: returned_slot,
                        })
                    );
                    let packet = state.iter().find(|packet| packet.id == s.id).unwrap();
                    assert_eq!(packet.binding, Binding::Returning(*activation));
                    assert_eq!(packet.capacity, s.capacity);
                    assert_eq!(packet.bytes, s.bytes);
                    assert!(packet.loans.is_empty() && s.loans.is_empty());
                    let id = role_check(&p, s);
                    match plan.frames()[*function].return_identity.unwrap() {
                        ex::ReturnIdentity::Fresh => assert!(id >= invocation.fresh_from),
                        ex::ReturnIdentity::TransferParam(formal) => {
                            let arg = plan.frames()[*function]
                                .params
                                .iter()
                                .position(|p| *p == ex::Parameter::Take(formal))
                                .unwrap();
                            assert_eq!(invocation.arguments[arg], Word::Owner(id));
                        }
                    }
                    assert!(
                        pending
                            .replace((*activation, *function, packet.clone()))
                            .is_none()
                    );
                }
            }
            role::Event::AcceptReturn {
                activation,
                destination,
                owner,
            } => {
                let (callee_activation, callee, packet) = pending.take().unwrap();
                assert_eq!(*activation, callee_activation);
                assert_eq!(owner.id, packet.id);
                assert_eq!(owner.capacity, packet.capacity);
                assert_eq!(owner.bytes, packet.bytes);
                assert_eq!(owner.binding, Binding::Local(*destination));
                let caller = p.stack.last().unwrap();
                assert_eq!(destination.frame, caller.activation);
                let frame = &plan.frames()[usize::from(caller.function)];
                assert!(matches!(
                    frame.slots[destination.local],
                    ex::FrameSlot::Owner { .. }
                ));
                // The actual accepted slot must be a declared owner-valued
                // call destination in this caller. The reference reports
                // acceptance explicitly; do not reconstruct it from names.
                assert!(frame.blocks.iter().flat_map(|b|&b.instructions).any(|op|matches!(op,ex::Instruction::Call(call) if call.callee==callee && matches!(call.result,ex::CallResult::Owner{dest,..} if dest.index()==destination.local))));
                accepted.push((*activation, destination.local, role_check(&p, owner)));
            }
        }
    }
    assert!(pending.is_none());
    (p, accepted)
}

fn compare(
    program: &ResourceProgram,
    plan: &ExecutionPlan,
    schedule: &[A],
    actual: &ResourceGraphObservation,
) -> u8 {
    let choices = responses(schedule);
    let source = source::run_detailed(program, &choices, 65_536).unwrap();
    let role = role::run(plan, &choices, 65_536).unwrap();
    let source::Completion::Returned(Value::U8(result)) = source.report.completion else {
        panic!("source incomplete")
    };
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
    assert_eq!(result, expected);
    assert_eq!(source.report.reserves_consumed, consumed);
    assert!(source.report.live.is_empty());
    assert_eq!(
        role.completion,
        role::Completion::Returned(Value::U8(expected))
    );
    assert_eq!(role.reserves_consumed, consumed);
    assert!(role.live.is_empty());
    let projected = source_projection(program, &source);
    let (roles, accepted) = role_projection(plan, &role);
    assert!(
        projected.stack.is_empty()
            && projected.live.is_empty()
            && roles.stack.is_empty()
            && roles.live.is_empty()
    );
    let without_reads: Vec<_> = projected
        .events
        .iter()
        .filter(|e| {
            !matches!(
                e,
                MachineEvent::Primitive {
                    operation: P::Len | P::Read,
                    ..
                }
            )
        })
        .cloned()
        .collect();
    assert_eq!(roles.events, without_reads);
    assert_eq!(roles.retired, projected.retired);
    assert_eq!(actual.events, projected.events);
    assert_eq!(actual.retired, projected.retired);
    assert_eq!(actual.allocations_consumed, consumed);
    assert_eq!(actual.unused_allocations, schedule.len() - consumed);
    assert_eq!(actual.elf.exit_arg, u64::from(expected));
    assert_eq!(actual.elf.exit, expected);

    // Independent literal checks constrain the source reference as well as
    // the machine comparison. First two created logical identities are the
    // peer/anchor roles; the transfer returns the same first owner, not a
    // fresh equal-byte owner. Cleanup order is fixed by source.
    assert_eq!(projected.retired, [1, 2]);
    let returned: Vec<_> = accepted.iter().map(|(_, _, id)| *id).collect();
    assert_eq!(
        returned,
        if expected == 30 || expected == 31 {
            vec![1, 2]
        } else {
            vec![1, 2, 1]
        }
    );
    if accepted.len() == 3 {
        assert_ne!(accepted[0].1, accepted[2].1);
    }
    let drops: Vec<_> = projected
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
    let reads: Vec<_> = projected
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
        assert!(projected.events.iter().any(|e|matches!(e,MachineEvent::Enter{arguments,..} if arguments==&[Word::Shared(1),Word::Shared(1)])));
        assert!(projected.events.iter().any(|e| matches!(
            e,
            MachineEvent::Return {
                result: Word::Unit,
                ..
            }
        )));
    }
    if expected == 42 {
        assert!(reads.contains(&0));
        assert!(projected.events.iter().any(|e|matches!(e,MachineEvent::Enter{arguments,..} if arguments==&[Word::Exclusive(1),Word::Shared(2)])));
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
    let plan = prepared.verified_plan().plan();
    let fixture = prepare_graph_fixture(&graph).unwrap();
    let mut results = Vec::new();
    for mask in 0u8..8 {
        let schedule = [4, 2, 1].map(|bit| {
            if mask & bit == 0 {
                A::Denied
            } else {
                A::Available
            }
        });
        let actual = fixture.observe(&schedule).unwrap();
        results.push(compare(&program, plan, &schedule, &actual));
    }
    assert_eq!(results, [30, 30, 30, 30, 31, 31, 32, 42]);
    let short = fixture.observe(&[A::Denied]).unwrap();
    assert_eq!(compare(&program, plan, &[A::Denied], &short), 30);
}

#[test]
fn private_graph_rejects_missing_excess_responses_and_mismatched_call_bindings() {
    let program = lower(SOURCE);
    let proof = verify_resource_program(&program).unwrap();
    let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&prepared).unwrap();
    let plan = prepared.verified_plan().plan();
    let fixture = prepare_graph_fixture(&graph).unwrap();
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
        assert!(
            fixture
                .observe(schedule)
                .unwrap_err()
                .contains("allocation schedule exhausted")
        );
    }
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
}

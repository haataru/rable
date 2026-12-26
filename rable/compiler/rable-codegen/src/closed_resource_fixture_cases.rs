//! Independent expected source traces for the private resource machine fixture.
//! No compiler-generated expected value, executable invocation or admission.
use super::prepare_fixture;
use rable_logic::{prepare_closed_resource_plan, verify_resource_program};
use rable_mir::resource_program::{ResourceProgram, lower_source};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_reference::{
    self as reference, Argument, BufferSnapshot, Completion, Event, Identity, Permission,
    ReserveResponse, ReturnValue,
};
use rable_semantics::{
    ResourceFixtureAllocation as Allocation, ResourceFixtureEvent as MachineEvent,
    ResourceFixtureFunction as Function, ResourceFixtureObservation,
    ResourceFixturePrimitive as Primitive, ResourceFixtureSnapshot as Snapshot,
    ResourceFixtureValue as Word,
};
use std::collections::BTreeMap;

// This existing independent Python-generated literal trace is checked by the
// original Rust projection. It uses no compiler, emitted artifact or machine
// observation. We then project the same independently interpreted source to
// the actual machine event vocabulary below.
#[path = "../../rable-semantics/tests/resource_record_builder.rs"]
mod oracle;

#[path = "closed_resource_fixture_native.rs"]
mod native;

fn function(program: &ResourceProgram, id: usize) -> Function {
    match program.functions[id].name.as_str() {
        "main" => Function::Main,
        "make_empty" => Function::MakeEmpty,
        "identity" => Function::Identity,
        "reserve_to" => Function::ReserveTo,
        "append_byte" => Function::AppendByte,
        "inspect_len" => Function::InspectLen,
        "inspect_byte" => Function::InspectByte,
        name => panic!("unexpected independent fixture function {name}"),
    }
}

fn scalar(value: Value) -> u64 {
    match value {
        Value::U64(v) => v,
        Value::U8(v) => u64::from(v),
        Value::Bool(v) => u64::from(v),
        Value::Unit => panic!("journal has no unit-valued function"),
    }
}

struct Invocation {
    activation: u64,
    function: Function,
    args: Vec<Word>,
}

#[derive(Default)]
struct Projection {
    // Identity is opaque in the reference too. Compare creation ordinals,
    // not numerical handle values, physical pointers or byte equality.
    identities: BTreeMap<Identity, u64>,
    live: BTreeMap<u64, Snapshot>,
    stack: Vec<Invocation>,
    retired: Vec<u64>,
    events: Vec<MachineEvent>,
}
impl Projection {
    fn current(&self) -> Vec<Snapshot> {
        self.live.values().cloned().collect()
    }

    fn snapshot(&self, source: &BufferSnapshot) -> Snapshot {
        Snapshot {
            id: self.identities[&source.id],
            capacity: source.capacity,
            bytes: source.bytes.clone(),
        }
    }

    fn check(&self, source: &BufferSnapshot) -> u64 {
        let snapshot = self.snapshot(source);
        assert_eq!(self.live[&snapshot.id], snapshot);
        snapshot.id
    }

    fn argument(&self, arg: &Argument) -> Word {
        match arg {
            Argument::Scalar(v) => Word::Scalar(scalar(*v)),
            Argument::Take(s) => Word::Owner(self.check(s)),
            Argument::Borrow(Permission::Shared, s) => Word::Shared(self.check(s)),
            Argument::Borrow(Permission::Exclusive, s) => Word::Exclusive(self.check(s)),
        }
    }

    fn primitive(
        &mut self,
        operation: Primitive,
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

    fn apply(&mut self, program: &ResourceProgram, event: &Event) {
        match event {
            Event::Enter {
                activation,
                function: id,
                arguments,
            } => {
                let function = function(program, *id);
                let args: Vec<_> = arguments.iter().map(|arg| self.argument(arg)).collect();
                // Both independently observed activation counters begin at
                // zero and count actual function entries, not primitives.
                let activation = *activation;
                self.events.push(MachineEvent::Enter {
                    activation,
                    function,
                    arguments: args.clone(),
                    state: self.current(),
                });
                self.stack.push(Invocation {
                    activation,
                    function,
                    args,
                });
            }
            Event::Empty(s) => {
                let before = self.current();
                let id = self.identities.len() as u64 + 1;
                assert!(self.identities.insert(s.id, id).is_none());
                assert_eq!((s.capacity, s.bytes.as_slice()), (0, &[][..]));
                assert!(self.live.insert(id, self.snapshot(s)).is_none());
                self.primitive(Primitive::New, id, Some(0), id as i64, before);
            }
            Event::Move { id, .. } => {
                // Transfer is an owning binding transition, not a new
                // backing allocation or a runtime storage primitive.
                assert!(self.live.contains_key(&self.identities[id]));
            }
            Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => {
                let id = self.check(before);
                // The fixed representation queries actual capacity before
                // deciding whether a positive growth is required. No-op
                // reserve consumes no abstract allocation choice.
                self.primitive(
                    Primitive::Cap,
                    id,
                    None,
                    before.capacity as i64,
                    self.current(),
                );
                if let Some(response) = response {
                    assert!(*target > before.capacity);
                    assert_eq!(*success, *response == ReserveResponse::Available);
                    let prior = self.current();
                    let next = self.snapshot(after);
                    assert_eq!(next.id, id);
                    assert_eq!(next.bytes, before.bytes);
                    assert_eq!(
                        next.capacity,
                        if *success { *target } else { before.capacity }
                    );
                    self.live.insert(id, next);
                    self.primitive(
                        Primitive::Grow,
                        id,
                        Some(*target),
                        if *success { 0 } else { -7 },
                        prior,
                    );
                } else {
                    assert!(*success && *target <= before.capacity);
                    self.check(after);
                }
            }
            Event::Push {
                byte,
                before,
                after,
                success,
            } => {
                let id = self.check(before);
                let prior = self.current();
                let next = self.snapshot(after);
                assert_eq!(next.id, id);
                assert_eq!(next.capacity, before.capacity);
                let mut bytes = before.bytes.clone();
                if *success {
                    bytes.push(*byte);
                }
                assert_eq!(next.bytes, bytes);
                self.live.insert(id, next);
                self.primitive(
                    Primitive::Push,
                    id,
                    Some(u64::from(*byte)),
                    if *success { 0 } else { -4 },
                    prior,
                );
            }
            Event::Drop(s) => {
                let id = self.check(s);
                let before = self.current();
                assert!(self.live.remove(&id).is_some());
                assert!(!self.retired.contains(&id));
                self.retired.push(id);
                self.primitive(Primitive::Release, id, None, 0, before);
            }
            Event::Return {
                activation,
                function: id,
                result,
                borrowed,
            } => {
                let called = self.stack.pop().expect("actual reference call stack");
                let function = function(program, *id);
                assert_eq!(called.activation, *activation);
                assert_eq!(called.function, function);
                for s in borrowed {
                    self.check(s);
                }
                let result = match result {
                    ReturnValue::Scalar(v) => Word::Scalar(scalar(*v)),
                    ReturnValue::Owner(s) => Word::Owner(self.check(s)),
                };
                // The independent source interpreter reports these read-only
                // primitives through the scalar callback's actual return.
                match (function, called.args.as_slice(), &result) {
                    (Function::InspectLen, [Word::Shared(owner)], Word::Scalar(len)) => {
                        assert_eq!(*len, self.live[owner].bytes.len() as u64);
                        self.primitive(Primitive::Len, *owner, None, *len as i64, self.current());
                    }
                    (
                        Function::InspectByte,
                        [Word::Shared(owner), Word::Scalar(index)],
                        Word::Scalar(byte),
                    ) => {
                        assert_eq!(*byte, u64::from(self.live[owner].bytes[*index as usize]));
                        self.primitive(
                            Primitive::Read,
                            *owner,
                            Some(*index),
                            *byte as i64,
                            self.current(),
                        );
                    }
                    (Function::Identity, [Word::Owner(given)], Word::Owner(returned)) => {
                        assert_eq!(given, returned);
                    }
                    (Function::Main, [], Word::Scalar(_))
                    | (Function::MakeEmpty, [], Word::Owner(_)) => (),
                    (
                        Function::ReserveTo | Function::AppendByte,
                        [Word::Exclusive(_), Word::Scalar(_)],
                        Word::Scalar(flag),
                    ) => {
                        assert!(*flag <= 1);
                    }
                    _ => panic!("unexpected independent journal return role"),
                }
                self.events.push(MachineEvent::Return {
                    activation: called.activation,
                    function,
                    result,
                    state: self.current(),
                });
            }
        }
    }
}

fn reference_schedule(schedule: &[Allocation]) -> Vec<ReserveResponse> {
    schedule
        .iter()
        .map(|decision| match decision {
            Allocation::Available => ReserveResponse::Available,
            Allocation::Denied => ReserveResponse::Denied,
        })
        .collect()
}

fn compare(
    program: &ResourceProgram,
    schedule: &[Allocation],
    observed: &ResourceFixtureObservation,
) {
    let choices = reference_schedule(schedule);
    let expected = reference::run(program, &choices, 65_536).unwrap();
    let Completion::Returned(Value::U8(code)) = expected.completion else {
        panic!("independent source did not complete: {expected:?}");
    };
    assert!(expected.live.is_empty());
    let mut projection = Projection::default();
    for event in &expected.events {
        projection.apply(program, event);
    }
    assert!(projection.live.is_empty() && projection.stack.is_empty());
    assert_eq!(observed.elf.exit_arg, u64::from(code));
    assert_eq!(observed.elf.exit, code);
    assert_eq!(observed.allocations_consumed, expected.reserves_consumed);
    assert_eq!(
        observed.unused_allocations,
        choices.len() - expected.reserves_consumed
    );
    // Assert a complete exact trace, not just selected snapshots or exit. The
    // expected projection is independent of observed machine code and data.
    assert_eq!(observed.events.len(), projection.events.len());
    for (index, (got, want)) in observed.events.iter().zip(&projection.events).enumerate() {
        assert_eq!(got, want, "{schedule:?}, event {index}");
    }
    assert_eq!(observed.retired, projection.retired);
    // Explicit no-leak identity check includes empty handles without maps.
    // The model's separate mapping/initialization checks must already have
    // accepted each actual recorded primitive; no physical address is needed
    // or taken from the expected reference trace.
    assert_eq!(observed.retired.len(), projection.identities.len());
}

fn journal() -> ResourceProgram {
    lower_source(&rable_syntax::parse(oracle::SOURCE).unwrap()).unwrap()
}

#[test]
fn exact_journal_machine_matches_independent_reference_all_eight_schedules() {
    let program = journal();
    // The existing pure reference must match every independent literal
    // journal.trace row before observing any emitted machine model.
    oracle::assert_traces(&program);
    let proof = verify_resource_program(&program).unwrap();
    let plan = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    use Allocation::{Available as A, Denied as D};
    for a in [D, A] {
        for b in [D, A] {
            for c in [D, A] {
                let schedule = [a, b, c];
                let observed = fixture.observe(&schedule).unwrap();
                compare(&program, &schedule, &observed);
            }
        }
    }
    // Explicitly distinguish unused supplied responses from missing required
    // responses. First denial completes, but either available prefix below
    // still requires another positive growth response.
    let observed = fixture.observe(&[D]).unwrap();
    compare(&program, &[D], &observed);
    for schedule in [&[][..], &[A][..], &[A, A][..]] {
        let expected = reference::run(&program, &reference_schedule(schedule), 65_536).unwrap();
        assert_eq!(
            expected.completion,
            Completion::Incomplete(reference::Incomplete::MissingReserveResponse)
        );
        assert!(
            fixture.observe(schedule).is_err(),
            "incomplete schedule {schedule:?}"
        );
    }
    assert!(fixture.observe(&[A, A, A, A]).is_err());
}

#[test]
fn private_machine_fixture_refuses_other_checked_graph_and_false_contract() {
    // A perfectly valid other resource proof cannot select this exact fixture.
    let other = lower_source(
        &rable_syntax::parse(
            "#[verified] fn main()->u64 effects [Alloc] ensures {result==42} {return 42;}",
        )
        .unwrap(),
    )
    .unwrap();
    let proof = verify_resource_program(&other).unwrap();
    let plan = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    assert!(prepare_fixture(&plan).is_err());
    // The existing application contract deliberately includes reserve denial
    // exits. Insisting on success only cannot obtain a preparation token.
    let false_source = oracle::SOURCE.replace(
        "result == 42 || result == 20 || result == 21 || result == 22",
        "result == 42",
    );
    assert_ne!(false_source, oracle::SOURCE);
    let false_program = lower_source(&rable_syntax::parse(&false_source).unwrap()).unwrap();
    assert!(verify_resource_program(&false_program).is_err());
}

//! Cross-check the eventual resource source fixture against a separately
//! generated pure logical oracle, not the proof engine or native execution.
use rable_mir::resource_program::{ResourceProgram, lower_source};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_reference::{
    Argument, BufferSnapshot, Completion, Event, Identity, Permission, Report, ReserveResponse,
    ReturnValue, run,
};
use std::collections::BTreeMap;

pub const SOURCE: &str =
    include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");
const EXPECTED: &str = include_str!("../../../tests/spec/resource-record-builder/journal.trace");

struct Invocation<'a> {
    activation: u64,
    name: &'a str,
    arguments: &'a [Argument],
    primitive_result: Option<ReturnValue>,
}

#[derive(Default)]
struct Projection<'a> {
    stack: Vec<Invocation<'a>>,
    identities: BTreeMap<Identity, usize>,
    live: BTreeMap<&'static str, BufferSnapshot>,
    retired: Vec<usize>,
    lines: Vec<String>,
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    if bytes.is_empty() {
        return "-".into();
    }
    let mut prefix = String::new();
    for byte in bytes {
        write!(prefix, "{byte:02x}").unwrap();
    }
    prefix
}

impl<'a> Projection<'a> {
    fn snapshot(&self) -> String {
        if self.live.is_empty() {
            return "-".into();
        }
        self.live
            .iter()
            .map(|(name, s)| {
                format!(
                    "{name}@{}:{}:{}",
                    self.identities[&s.id],
                    s.capacity,
                    hex(&s.bytes)
                )
            })
            .collect::<Vec<_>>()
            .join(",")
    }

    fn place(&self, id: Identity) -> &'static str {
        self.live
            .iter()
            .find(|(_, s)| s.id == id)
            .map(|(&place, _)| place)
            .expect("observed identity must be live")
    }

    fn check(&self, s: &BufferSnapshot) {
        assert_eq!(&self.live[self.place(s.id)], s);
    }

    fn record(
        &mut self,
        op: &str,
        place: &str,
        arg: impl ToString,
        result: impl ToString,
        before: String,
    ) {
        let after = self.snapshot();
        self.lines.push(format!(
            "E|{op}|{place}|{}|{}|{before}|{after}",
            arg.to_string(),
            result.to_string()
        ));
    }

    fn observe_primitive(&mut self, helper: &str, actual: ReturnValue) {
        let invoked = self.stack.last_mut().expect("active helper");
        assert_eq!(invoked.name, helper);
        assert!(invoked.primitive_result.replace(actual).is_none());
    }

    fn enter(
        &mut self,
        p: &'a ResourceProgram,
        activation: u64,
        function: usize,
        arguments: &'a [Argument],
    ) {
        let name = p.functions[function].name.as_str();
        for arg in arguments {
            if let Argument::Take(s) | Argument::Borrow(_, s) = arg {
                self.check(s);
            }
        }
        self.stack.push(Invocation {
            activation,
            name,
            arguments,
            primitive_result: None,
        });
    }

    fn primitive(&mut self, event: &Event) {
        let before_state = self.snapshot();
        match event {
            Event::Empty(s) => {
                let serial = self.identities.len() + 1;
                let place = match serial {
                    1 => "journal",
                    2 => "peer",
                    _ => panic!("unexpected allocation"),
                };
                assert_eq!(s.capacity, 0);
                assert!(s.bytes.is_empty());
                assert!(self.identities.insert(s.id, serial).is_none());
                assert!(self.live.insert(place, s.clone()).is_none());
                self.record("make", place, "-", serial, before_state);
                self.observe_primitive("make_empty", ReturnValue::Owner(s.clone()));
            }
            Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => {
                self.check(before);
                assert_eq!(before.id, after.id);
                assert_eq!(before.bytes, after.bytes);
                let place = self.place(before.id);
                assert!(matches!(self.stack.last().unwrap().arguments,
                    [Argument::Borrow(Permission::Exclusive, s), Argument::Scalar(Value::U64(t))]
                    if s == before && t == target));
                assert_eq!(response.is_some(), *target > before.capacity);
                if let Some(response) = response {
                    assert_eq!(*success, *response == ReserveResponse::Available);
                } else {
                    assert!(*success);
                }
                self.live.insert(place, after.clone());
                self.record("reserve", place, target, u8::from(*success), before_state);
                self.observe_primitive("reserve_to", ReturnValue::Scalar(Value::Bool(*success)));
            }
            Event::Push {
                byte,
                before,
                after,
                success,
            } => {
                self.check(before);
                assert_eq!(before.id, after.id);
                let place = self.place(before.id);
                assert!(matches!(self.stack.last().unwrap().arguments,
                    [Argument::Borrow(Permission::Exclusive, s), Argument::Scalar(Value::U8(v))]
                    if s == before && v == byte));
                self.live.insert(place, after.clone());
                self.record("push", place, byte, u8::from(*success), before_state);
                self.observe_primitive("append_byte", ReturnValue::Scalar(Value::Bool(*success)));
            }
            Event::Drop(s) => {
                self.check(s);
                assert_eq!(self.stack.last().unwrap().name, "main");
                let place = self.place(s.id);
                let serial = self.identities[&s.id];
                self.live.remove(place);
                assert!(!self.retired.contains(&serial));
                self.retired.push(serial);
                self.record("drop", place, "-", serial, before_state);
            }
            Event::Move { id, .. } => {
                // Local moves inside an activation have no additional
                // application-level owner effect; reconcile the ID anyway.
                self.place(*id);
            }
            _ => panic!("not a primitive event"),
        }
    }

    fn returned(
        &mut self,
        p: &ResourceProgram,
        activation: u64,
        function: usize,
        result: &ReturnValue,
        borrowed: &[BufferSnapshot],
    ) {
        let Invocation {
            activation: expected_activation,
            name,
            arguments,
            primitive_result,
        } = self.stack.pop().expect("matching entry");
        assert_eq!(activation, expected_activation);
        assert_eq!(name, p.functions[function].name);
        let expected_borrows: Vec<_> = arguments
            .iter()
            .filter_map(|arg| match arg {
                Argument::Borrow(_, s) => Some(self.live[self.place(s.id)].clone()),
                _ => None,
            })
            .collect();
        assert_eq!(borrowed, expected_borrows);
        if let Some(expected) = primitive_result {
            // Validate actual return booleans/owning results, not just
            // the primitive event's result or the final application status.
            assert_eq!(result, &expected);
            return;
        }
        let before = self.snapshot();
        match (name, arguments, result) {
            ("identity", [Argument::Take(original)], ReturnValue::Owner(returned)) => {
                assert_eq!(original, returned);
                self.check(returned);
                assert_eq!(self.place(returned.id), "journal");
                self.live.remove("journal");
                assert!(self.live.insert("current", returned.clone()).is_none());
                self.record(
                    "pass",
                    "journal",
                    "current",
                    self.identities[&returned.id],
                    before,
                );
            }
            (
                "inspect_len",
                [Argument::Borrow(Permission::Shared, s)],
                ReturnValue::Scalar(Value::U64(length)),
            ) => {
                self.check(s);
                assert_eq!(*length, s.bytes.len() as u64);
                let place = self.place(s.id);
                self.record("len", place, "-", length, before);
            }
            (
                "inspect_byte",
                [
                    Argument::Borrow(Permission::Shared, s),
                    Argument::Scalar(Value::U64(index)),
                ],
                ReturnValue::Scalar(Value::U8(byte)),
            ) => {
                self.check(s);
                assert_eq!(Some(byte), s.bytes.get(*index as usize));
                let place = self.place(s.id);
                self.record("at", place, index, byte, before);
            }
            ("main", [], ReturnValue::Scalar(Value::U8(_))) => {
                assert!(self.live.is_empty());
                assert!(self.stack.is_empty());
            }
            _ => panic!("unexpected helper result: {name} {result:?}"),
        }
    }

    fn apply(&mut self, p: &'a ResourceProgram, event: &'a Event) {
        match event {
            Event::Enter {
                activation,
                function,
                arguments,
            } => self.enter(p, *activation, *function, arguments),
            Event::Return {
                activation,
                function,
                result,
                borrowed,
            } => {
                self.returned(p, *activation, *function, result, borrowed);
            }
            _ => self.primitive(event),
        }
    }
}

fn project(p: &ResourceProgram, bits: &str, report: &Report) -> String {
    let Completion::Returned(Value::U8(code)) = report.completion else {
        panic!("non-normal record trace {bits}: {:?}", report.completion);
    };
    assert!(report.live.is_empty());
    let mut projection = Projection::default();
    for event in &report.events {
        projection.apply(p, event);
    }
    assert!(projection.live.is_empty());
    assert!(projection.stack.is_empty());
    projection.retired.sort_unstable();
    let retired = projection
        .retired
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",");
    let mut lines = vec![format!(
        "S|{bits}|{code}|{}|{retired}",
        report.reserves_consumed
    )];
    lines.append(&mut projection.lines);
    lines.push("X".into());
    lines.join("\n")
}

pub fn assert_traces(program: &ResourceProgram) {
    let mut all = Vec::new();
    for initial in [false, true] {
        for peer in [false, true] {
            for growth in [false, true] {
                let bits = format!(
                    "{}{}{}",
                    u8::from(initial),
                    u8::from(peer),
                    u8::from(growth)
                );
                let schedule = [initial, peer, growth].map(|decision| {
                    if decision {
                        ReserveResponse::Available
                    } else {
                        ReserveResponse::Denied
                    }
                });
                let report = run(program, &schedule, 65536).expect("typed graph checks");
                all.push(project(program, &bits, &report));
            }
        }
    }
    assert_eq!(all.join("\n"), EXPECTED.replace("\r\n", "\n").trim_end());
}

#[test]
fn actual_record_builder_source_matches_pure_oracle_trace() {
    let source = rable_syntax::parse(SOURCE).expect("record-builder source parses");
    let program = lower_source(&source).expect("record-builder typed lowering");
    assert_traces(&program);
}

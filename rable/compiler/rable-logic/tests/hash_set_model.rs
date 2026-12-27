//! Concrete set facade over the actual resolved HashMapModel library, with
//! independent BTreeSet membership and physical slot oracle. Pure MIR only.
use rable_logic::{Verdict, verify};
use rable_mir::{ModuleUnit, Program, lower, resolve_modules};
use rable_semantics::{Outcome, Value, execute};
use std::collections::BTreeSet;

const MAP: &str = include_str!("../../../library/hash_map_model.rb");
const SET: &str = include_str!("../../../library/hash_set_model.rb");
const KEYS: [u64; 6] = [0, 1, 3, 7, u64::MAX - 1, u64::MAX];

fn program(root: &str) -> Program {
    let unit = |path: Vec<String>, text: &str, offset: usize| ModuleUnit {
        path,
        file: rable_syntax::parse_module(text).unwrap(),
        offset,
    };
    let root = unit(vec![], root, 0);
    let map = unit(vec!["hash_map_model".into()], MAP, 100_000);
    let set = unit(vec!["hash_set_model".into()], SET, 200_000);
    lower(&resolve_modules(&[root, map, set]).unwrap()).unwrap()
}
fn call(p: &Program, name: &str, args: &[Value]) -> Value {
    let full = p
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .filter(|n| n.ends_with(&format!("_{name}")))
        .collect::<Vec<_>>();
    assert_eq!(full.len(), 1, "{name}");
    match execute(p, full[0], args, 100_000) {
        Outcome::Returned(v) => v,
        other => panic!("{name} args={args:?}: {other:?}"),
    }
}
fn record(v: Value, kind: &str) -> Vec<Value> {
    let Value::Record { name, fields } = v else {
        panic!("expected {kind} record")
    };
    assert!(name.ends_with(kind), "{name} != {kind}");
    fields
}
fn array(v: [u64; 4]) -> Value {
    Value::Array(v.into_iter().map(Value::U64).collect())
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Oracle {
    cap: usize,
    slots: [Option<u64>; 4],
    keys: [u64; 4],
    logical: BTreeSet<u64>,
}
impl Oracle {
    fn new(cap: usize) -> Self {
        Self {
            cap,
            slots: [None; 4],
            keys: [0; 4],
            logical: BTreeSet::new(),
        }
    }
    fn insert(&mut self, key: u64) -> u8 {
        if self.logical.contains(&key) {
            return 1;
        }
        if self.logical.len() == self.cap {
            return 2;
        }
        let start = (key % self.cap as u64) as usize;
        let pos = (start..self.cap)
            .chain(0..start)
            .find(|i| self.slots[*i].is_none())
            .unwrap();
        self.keys[pos] = key;
        self.slots[pos] = Some(key);
        assert!(self.logical.insert(key));
        0
    }
    fn remove(&mut self, key: u64) -> bool {
        if !self.logical.remove(&key) {
            return false;
        }
        let i = self.slots.iter().position(|k| *k == Some(key)).unwrap();
        self.slots[i] = None;
        true
    }
    fn grow(&mut self, n: u64, available: bool) -> u8 {
        if n <= self.cap as u64 || n > 4 {
            return 1;
        }
        if !available {
            return 2;
        }
        let mut next = Self::new(n as usize);
        for key in self.slots.into_iter().flatten() {
            assert_eq!(next.insert(key), 0)
        }
        assert_eq!(next.logical, self.logical);
        *self = next;
        0
    }
    fn check(&self, state: &Value) {
        let [table]: [Value; 1] = record(state.clone(), "HashSetModel").try_into().unwrap();
        let fields = record(table, "HashMapModel");
        assert_eq!(
            fields,
            vec![
                array(self.keys),
                array([0; 4]),
                array(self.slots.map(|x| u64::from(x.is_some()))),
                Value::U64(self.cap as u64)
            ]
        );
    }
}
fn insert(p: &Program, state: &mut Value, oracle: &mut Oracle, key: u64) {
    let before = state.clone();
    let status = oracle.insert(key);
    let [next, result]: [Value; 2] = record(
        call(p, "set_insert", &[before.clone(), Value::U64(key)]),
        "HashSetInsert",
    )
    .try_into()
    .unwrap();
    assert_eq!(result, Value::U8(status));
    if status != 0 {
        assert_eq!(before, next)
    }
    oracle.check(&next);
    *state = next;
}
fn remove(p: &Program, state: &mut Value, oracle: &mut Oracle, key: u64) {
    let before = state.clone();
    let removed = oracle.remove(key);
    let [next, result]: [Value; 2] = record(
        call(p, "set_remove", &[before.clone(), Value::U64(key)]),
        "HashSetRemove",
    )
    .try_into()
    .unwrap();
    assert_eq!(result, Value::Bool(removed));
    if !removed {
        assert_eq!(before, next)
    }
    oracle.check(&next);
    *state = next;
}
fn grow(p: &Program, state: &mut Value, oracle: &mut Oracle, requested: u64, available: bool) {
    let before = state.clone();
    let status = oracle.grow(requested, available);
    let [next, result]: [Value; 2] = record(
        call(
            p,
            "set_grow",
            &[
                before.clone(),
                Value::U64(requested),
                Value::Bool(available),
            ],
        ),
        "HashSetGrow",
    )
    .try_into()
    .unwrap();
    assert_eq!(result, Value::U8(status));
    if status != 0 {
        assert_eq!(before, next)
    }
    oracle.check(&next);
    *state = next;
}
fn observe(p: &Program, state: &Value, oracle: &Oracle) {
    for key in KEYS {
        assert_eq!(
            call(p, "set_contains", &[state.clone(), Value::U64(key)]),
            Value::Bool(oracle.logical.contains(&key))
        );
    }
    assert_eq!(
        call(p, "set_len", std::slice::from_ref(state)),
        Value::U64(oracle.logical.len() as u64)
    );
    let mut keys = BTreeSet::new();
    let mut cursor = 0;
    for _ in 0..=oracle.cap {
        let v = record(
            call(p, "set_next", &[state.clone(), Value::U64(cursor as u64)]),
            "HashSetItem",
        );
        match oracle.slots[cursor..oracle.cap]
            .iter()
            .position(Option::is_some)
            .map(|p| cursor + p)
        {
            Some(pos) => {
                let key = oracle.slots[pos].unwrap();
                assert_eq!(
                    v,
                    vec![
                        Value::Bool(true),
                        Value::U64(pos as u64),
                        Value::U64((pos + 1) as u64),
                        Value::U64(key)
                    ]
                );
                assert!(keys.insert(key));
                cursor = pos + 1;
            }
            None => {
                assert_eq!(
                    v,
                    vec![
                        Value::Bool(false),
                        Value::U64(oracle.cap as u64),
                        Value::U64(oracle.cap as u64),
                        Value::U64(0)
                    ]
                );
                assert_eq!(keys, oracle.logical);
                return;
            }
        }
    }
    panic!("set snapshot iteration did not terminate")
}
const ROOT: &str = "mod hash_map_model; mod hash_set_model;";
#[test]
fn hash_set_facade_exact_contracts_and_set_oracle() {
    let p = program(ROOT);
    let report = verify(&p);
    assert!(
        report.verified.is_some(),
        "{:?}",
        report
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    assert!(report.findings.iter().all(|f| f.verdict == Verdict::Proved));
    for cap in 0..=4 {
        for a in KEYS {
            for b in KEYS {
                let mut oracle = Oracle::new(cap);
                let mut state = call(&p, "set_empty", &[Value::U64(cap as u64)]);
                oracle.check(&state);
                insert(&p, &mut state, &mut oracle, a);
                insert(&p, &mut state, &mut oracle, b);
                insert(&p, &mut state, &mut oracle, a);
                observe(&p, &state, &oracle);
                remove(&p, &mut state, &mut oracle, a);
                remove(&p, &mut state, &mut oracle, a);
                observe(&p, &state, &oracle);
                grow(&p, &mut state, &mut oracle, (cap + 1) as u64, false);
                grow(&p, &mut state, &mut oracle, (cap + 1) as u64, true);
                observe(&p, &state, &oracle);
                insert(&p, &mut state, &mut oracle, a);
                grow(&p, &mut state, &mut oracle, u64::MAX, true);
                observe(&p, &state, &oracle);
            }
        }
    }
    // Same home slot, wraparound, full duplicate, full absent insertion,
    // removal ahead of collided followers, and reuse of the single vacancy.
    let mut oracle = Oracle::new(4);
    let mut state = call(&p, "set_empty", &[Value::U64(4)]);
    for key in [3, 7, 11, 15, 19, 3] {
        insert(&p, &mut state, &mut oracle, key);
    }
    remove(&p, &mut state, &mut oracle, 3);
    insert(&p, &mut state, &mut oracle, 19);
    observe(&p, &state, &oracle);
}

#[test]
fn duplicate_set_insertion_cannot_be_proved_new() {
    let p = program(
        r#"
mod hash_map_model; mod hash_set_model;
use crate::hash_set_model::set_empty;
use crate::hash_set_model::set_insert;
#[verified] #[total]
fn false_obligation()->u8 ensures{result==0}{
    let s=set_empty(1);
    let first=set_insert(s,18446744073709551615);
    let duplicate=set_insert(first.state,18446744073709551615);
    return duplicate.status;
}
"#,
    );
    let result = verify(&p);
    assert!(result.verified.is_none());
    assert!(
        result
            .findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        result.findings
    );
}

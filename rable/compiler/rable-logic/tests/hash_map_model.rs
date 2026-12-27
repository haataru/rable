//! Independent associative-map and concrete-slot oracle. Pure MIR only;
//! no generated ELF, allocator or host I/O is exercised.
use rable_logic::{Verdict, verify};
use rable_mir::lower;
use rable_semantics::{Outcome, Value, execute};
use std::collections::BTreeMap;

const SOURCE: &str = include_str!("../../../library/hash_map_model.rb");
const KEYS: [u64; 6] = [0, 1, 3, 4, u64::MAX - 1, u64::MAX];

fn map_word(name: &str, fields: Vec<Value>) -> Value {
    Value::Record {
        name: name.into(),
        fields,
    }
}
fn words(array: [u64; 4]) -> Value {
    Value::Array(array.into_iter().map(Value::U64).collect())
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Table {
    slots: [Option<(u64, u64)>; 4],
    keys: [u64; 4],
    vals: [u64; 4],
    cap: usize,
    logical: BTreeMap<u64, u64>,
}
impl Table {
    fn new(cap: usize) -> Self {
        Self {
            slots: [None; 4],
            keys: [0; 4],
            vals: [0; 4],
            cap,
            logical: BTreeMap::new(),
        }
    }
    fn value(&self) -> Value {
        map_word(
            "HashMapModel",
            vec![
                words(self.keys),
                words(self.vals),
                words(self.slots.map(|x| u64::from(x.is_some()))),
                Value::U64(self.cap as u64),
            ],
        )
    }
    fn get(&self, key: u64) -> Value {
        let pos = self.slots[..self.cap]
            .iter()
            .position(|v| v.is_some_and(|(k, _)| k == key));
        let value = self.logical.get(&key).copied();
        assert_eq!(pos.is_some(), value.is_some());
        map_word(
            "HashLookup",
            vec![
                Value::Bool(pos.is_some()),
                Value::U64(pos.unwrap_or(self.cap) as u64),
                Value::U64(value.unwrap_or(0)),
            ],
        )
    }
    fn put(&mut self, key: u64, value: u64) -> Value {
        let (status, pos, previous) = if let Some(old) = self.logical.get(&key).copied() {
            let pos = self
                .slots
                .iter()
                .position(|v| v.is_some_and(|(k, _)| k == key))
                .unwrap();
            self.logical.insert(key, value);
            self.slots[pos] = Some((key, value));
            self.vals[pos] = value;
            (1, pos, old)
        } else if self.logical.len() == self.cap {
            (2, self.cap, 0)
        } else {
            let home = (key % self.cap as u64) as usize;
            let pos = (home..self.cap)
                .chain(0..home)
                .find(|&i| self.slots[i].is_none())
                .unwrap();
            self.logical.insert(key, value);
            self.slots[pos] = Some((key, value));
            self.keys[pos] = key;
            self.vals[pos] = value;
            (0, pos, 0)
        };
        map_word(
            "HashPut",
            vec![
                self.value(),
                Value::U8(status),
                Value::U64(pos as u64),
                Value::U64(previous),
                Value::U64(if status == 0 {
                    key % self.cap as u64
                } else {
                    0
                }),
                Value::U64(if status == 0 {
                    key / self.cap as u64
                } else {
                    0
                }),
            ],
        )
    }
    fn remove(&mut self, key: u64) -> Value {
        let (removed, pos, previous) = if let Some(previous) = self.logical.remove(&key) {
            let pos = self.slots[..self.cap]
                .iter()
                .position(|v| v.is_some_and(|(k, _)| k == key))
                .unwrap();
            self.slots[pos] = None;
            (true, pos, previous)
        } else {
            (false, self.cap, 0)
        };
        map_word(
            "HashRemove",
            vec![
                self.value(),
                Value::Bool(removed),
                Value::U64(pos as u64),
                Value::U64(previous),
            ],
        )
    }
    fn grow(&mut self, requested: u64, available: bool) -> Value {
        let status = if requested <= self.cap as u64 || requested > 4 {
            1
        } else if !available {
            2
        } else {
            let mut next = Self::new(requested as usize);
            for (key, value) in self.slots.into_iter().flatten() {
                let _ = next.put(key, value);
            }
            assert_eq!(self.logical, next.logical);
            *self = next;
            0
        };
        map_word("HashGrow", vec![self.value(), Value::U8(status)])
    }
    fn item(&self, cursor: usize) -> (Value, Option<(u64, u64)>, usize) {
        let pos = (cursor..self.cap).find(|&i| self.slots[i].is_some());
        let (item, next) = if let Some(i) = pos {
            (self.slots[i], i + 1)
        } else {
            (None, self.cap)
        };
        let (key, value) = item.unwrap_or((0, 0));
        (
            map_word(
                "HashItem",
                vec![
                    Value::Bool(item.is_some()),
                    Value::U64(pos.unwrap_or(self.cap) as u64),
                    Value::U64(next as u64),
                    Value::U64(key),
                    Value::U64(value),
                ],
            ),
            item,
            next,
        )
    }
}

fn source(text: &str) -> rable_mir::Program {
    lower(&rable_syntax::parse_module(text).unwrap().program).unwrap()
}
fn check(p: &rable_mir::Program, name: &str, args: &[Value], expected: Value) {
    assert_eq!(
        execute(p, name, args, 100_000),
        Outcome::Returned(expected),
        "{name} args={args:?}"
    );
}
fn put(p: &rable_mir::Program, t: &mut Table, key: u64, value: u64) {
    let before = t.value();
    let expected = t.put(key, value);
    check(
        p,
        "hash_put",
        &[before, Value::U64(key), Value::U64(value)],
        expected,
    );
}
fn remove(p: &rable_mir::Program, t: &mut Table, key: u64) {
    let before = t.value();
    let expected = t.remove(key);
    check(p, "hash_remove", &[before, Value::U64(key)], expected);
}
fn grow(p: &rable_mir::Program, t: &mut Table, cap: u64, available: bool) {
    let before = t.value();
    let expected = t.grow(cap, available);
    check(
        p,
        "hash_grow",
        &[before, Value::U64(cap), Value::Bool(available)],
        expected,
    );
}
fn observe(p: &rable_mir::Program, t: &Table) {
    for key in KEYS {
        check(p, "hash_get", &[t.value(), Value::U64(key)], t.get(key));
    }
    let mut cursor = 0;
    let mut iter = BTreeMap::new();
    loop {
        let (expected, item, next) = t.item(cursor);
        check(
            p,
            "hash_next",
            &[t.value(), Value::U64(cursor as u64)],
            expected,
        );
        if let Some((key, value)) = item {
            assert!(iter.insert(key, value).is_none());
            assert!(next > cursor);
            cursor = next;
        } else {
            break;
        }
    }
    assert_eq!(iter, t.logical);
}

#[test]
fn finite_hash_map_exact_source_contracts_and_associative_oracle() {
    let p = source(SOURCE);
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
    // Exercise every initial logical capacity, colliding/repeated/maximal
    // keys, deletion of a probe predecessor, full replacement, denied
    // growth with unchanged stale cells, and successful rehash under the
    // new modulus. Every operation receives independently formed input.
    for cap in 0..=4 {
        for a in KEYS {
            for b in KEYS {
                for c in [0, 3, u64::MAX] {
                    let mut t = Table::new(cap);
                    check(&p, "hash_empty", &[Value::U64(cap as u64)], t.value());
                    put(&p, &mut t, a, 0);
                    put(&p, &mut t, b, u64::MAX);
                    put(&p, &mut t, c, 93);
                    put(&p, &mut t, a, 42);
                    observe(&p, &t);
                    remove(&p, &mut t, a);
                    remove(&p, &mut t, a);
                    observe(&p, &t);
                    let requested = (cap + 1) as u64;
                    let old = t.clone();
                    grow(&p, &mut t, requested, false);
                    assert_eq!(t, old);
                    grow(&p, &mut t, requested, true);
                    observe(&p, &t);
                    put(&p, &mut t, a, 19);
                    observe(&p, &t);
                    let old = t.clone();
                    grow(&p, &mut t, u64::MAX, true);
                    assert_eq!(t, old);
                }
            }
        }
    }
    // Collision wrap-around and each slot of a completely filled table.
    let mut t = Table::new(4);
    for key in [3, 7, 11, 15, 19] {
        put(&p, &mut t, key, key);
    }
    put(&p, &mut t, 3, 7);
    remove(&p, &mut t, 3);
    put(&p, &mut t, 19, 99);
    observe(&p, &t);
}

#[test]
fn allocation_denial_cannot_be_proved_as_successful_rehash() {
    let text = format!(
        "{SOURCE}\n{}",
        r#"
#[verified] #[total]
fn false_obligation()->u8 ensures{result==0}{
    let t=hash_empty(1);
    let r=hash_grow(t,2,false);
    return r.status;
}
"#
    );
    let p = source(&text);
    let result = verify(&p);
    assert!(result.verified.is_none());
    assert!(
        result
            .findings
            .iter()
            .filter(|f| f.function != "false_obligation")
            .all(|f| f.verdict == Verdict::Proved)
    );
    assert!(
        result
            .findings
            .iter()
            .any(|f| f.function == "false_obligation" && f.verdict == Verdict::Refuted),
        "{:?}",
        result.findings
    );
}

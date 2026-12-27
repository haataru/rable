//! Independent typed map/set logical and slot oracle; no target execution.
use rable_mir::{
    Ty,
    owned_sequence::{LoanMode, Value as MirCopyValue},
};
use rable_semantics::{
    dynamic_map_reference::Error as RawError,
    resource_reference::ReserveResponse::{self, Available, Denied},
    typed_map_reference::{
        CollectionType, Error, Growth, GrowthResult, Item, Limits, Put, Scalar, ScalarError,
        ScalarKind, SetPut, Slot, Store,
    },
};
use std::collections::{BTreeMap, BTreeSet};

fn limits() -> Limits {
    Limits {
        table_slots: 32,
        live_and_temporary_slots: 64,
        owners: 4,
        loans: 8,
        generations: 256,
    }
}
const KINDS: [ScalarKind; 4] = [
    ScalarKind::Bool,
    ScalarKind::U8,
    ScalarKind::I16,
    ScalarKind::U64,
];
fn values(kind: ScalarKind) -> Vec<Scalar> {
    match kind {
        ScalarKind::Bool => vec![Scalar::Bool(false), Scalar::Bool(true)],
        ScalarKind::U8 => [0, 1, 3, 5, 255].map(Scalar::U8).to_vec(),
        ScalarKind::I16 => [0, 1, -1, i16::MIN, i16::MAX].map(Scalar::I16).to_vec(),
        ScalarKind::U64 => [0, 1, 3, 5, u64::MAX].map(Scalar::U64).to_vec(),
    }
}
/// Independent mathematical word encoding, not the implementation's hash.
fn word(value: Scalar) -> u64 {
    match value {
        Scalar::Bool(false) => 0,
        Scalar::Bool(true) => 1,
        Scalar::U8(v) => v.into(),
        Scalar::I16(v) if v >= 0 => v as u64,
        Scalar::I16(v) => (65_536i32 + i32::from(v)) as u64,
        Scalar::U64(v) => v,
    }
}

#[test]
fn exact_scalar_word_roundtrip_and_same_type_eq_hash_laws() {
    for (kind, last) in [
        (ScalarKind::Bool, 1),
        (ScalarKind::U8, 255),
        (ScalarKind::I16, 65_535),
    ] {
        let mut canonical = BTreeSet::new();
        for bits in 0..=last {
            let value = kind.decode(bits).unwrap();
            assert_eq!(value.kind(), kind);
            assert_eq!(kind.encode(value), Ok(bits));
            assert_eq!(word(value), bits);
            assert_eq!(kind.hash(value), Ok(bits));
            assert_eq!(kind.equal(value, value), Ok(true));
            assert!(canonical.insert(value));
            if bits != last {
                let other = kind.decode(bits + 1).unwrap();
                assert_eq!(kind.equal(value, other), Ok(false));
                assert_eq!(kind.equal(other, value), Ok(false));
            }
        }
        assert_eq!(canonical.len() as u64, last + 1);
        assert!(matches!(
            kind.decode(last + 1),
            Err(ScalarError::Noncanonical { .. })
        ));
        assert!(matches!(
            kind.decode(u64::MAX),
            Err(ScalarError::Noncanonical { .. })
        ));
    }
    let scalar64 = [
        0,
        1,
        255,
        256,
        32_768,
        65_535,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ]
    .map(Scalar::U64);
    for a in scalar64 {
        assert_eq!(ScalarKind::U64.decode(word(a)), Ok(a));
        for b in scalar64 {
            assert_eq!(ScalarKind::U64.equal(a, b), Ok(a == b));
            if a == b {
                assert_eq!(ScalarKind::U64.hash(a), ScalarKind::U64.hash(b));
            }
            for c in scalar64 {
                if ScalarKind::U64.equal(a, b) == Ok(true)
                    && ScalarKind::U64.equal(b, c) == Ok(true)
                {
                    assert_eq!(ScalarKind::U64.equal(a, c), Ok(true));
                }
            }
        }
    }
    assert_eq!(ScalarKind::I16.encode(Scalar::I16(-1)), Ok(65_535));
    assert!(matches!(
        ScalarKind::I16.decode(u64::MAX),
        Err(ScalarError::Noncanonical { .. })
    ));
    // Identical canonical bit words across domains never imply type equality.
    for k in KINDS {
        for other in KINDS {
            if k != other {
                let a = k.decode(1).unwrap();
                let b = other.decode(1).unwrap();
                assert_ne!(a, b);
                assert!(matches!(k.hash(b), Err(ScalarError::WrongScalar { .. })));
                assert!(matches!(
                    k.equal(a, b),
                    Err(ScalarError::WrongScalar { .. })
                ));
            }
        }
    }
}

#[test]
fn exact_mir_scalar_admission_does_not_erase_nominal_types() {
    for (ty, kind) in [
        (Ty::Bool, ScalarKind::Bool),
        (Ty::U8, ScalarKind::U8),
        (Ty::I16, ScalarKind::I16),
        (Ty::U64, ScalarKind::U64),
    ] {
        assert_eq!(ScalarKind::from_mir(&ty), Ok(kind));
        assert_eq!(
            CollectionType::map(&ty, &Ty::Bool),
            Ok(CollectionType::Map {
                key: kind,
                value: ScalarKind::Bool
            })
        );
        assert_eq!(
            CollectionType::set(&ty),
            Ok(CollectionType::Set { key: kind })
        );
    }
    for ty in [
        Ty::I8,
        Ty::I32,
        Ty::I64,
        Ty::U16,
        Ty::U32,
        Ty::Unit,
        Ty::Array(Box::new(Ty::U8), 1),
        Ty::Slice(Box::new(Ty::U8)),
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::U8),
        },
        Ty::Ref {
            mutable: true,
            inner: Box::new(Ty::U8),
        },
        Ty::Record {
            name: "First".into(),
            fields: vec![("value".into(), Ty::U8)],
        },
        Ty::Record {
            name: "Second".into(),
            fields: vec![("value".into(), Ty::U8)],
        },
        Ty::Enum {
            name: "ByteLike".into(),
            variants: vec!["Zero".into(), "One".into()],
        },
        Ty::Sum {
            name: "MaybeByte".into(),
            variants: vec![("Some".into(), vec![Ty::U8])],
        },
    ] {
        assert_eq!(ScalarKind::from_mir(&ty), Err(ScalarError::UnsupportedType));
        assert_eq!(
            CollectionType::map(&ty, &Ty::Bool),
            Err(ScalarError::UnsupportedType)
        );
        assert_eq!(
            CollectionType::map(&Ty::Bool, &ty),
            Err(ScalarError::UnsupportedType)
        );
        assert_eq!(CollectionType::set(&ty), Err(ScalarError::UnsupportedType));
    }
    for value in [
        MirCopyValue::I8(1),
        MirCopyValue::U16(1),
        MirCopyValue::Array(vec![MirCopyValue::U8(1)]),
        MirCopyValue::Record {
            name: "First".into(),
            fields: vec![MirCopyValue::U8(1)],
        },
    ] {
        assert_eq!(
            Scalar::from_mir_copy(&value),
            Err(ScalarError::UnsupportedType)
        );
    }
    assert_eq!(
        Scalar::from_mir_copy(&MirCopyValue::I16(i16::MIN)),
        Ok(Scalar::I16(i16::MIN))
    );
}

/// BTreeMap represents logical members separately from cyclic physical slots.
/// The order is modeled by modular offsets and typed equality; never use the
/// implementation's raw Store/encoding/lookup to create expected state.
struct Oracle {
    entries: BTreeMap<Scalar, Scalar>,
    slots: Vec<Slot>,
    key: ScalarKind,
    value: ScalarKind,
    revision: u64,
}
impl Oracle {
    fn new(key: ScalarKind, value: ScalarKind, cap: usize) -> Self {
        Self {
            entries: BTreeMap::new(),
            slots: vec![
                Slot {
                    occupied: false,
                    key: values(key)[0],
                    value: Some(values(value)[0])
                };
                cap
            ],
            key,
            value,
            revision: 0,
        }
    }
    fn put(&mut self, key: Scalar, value: Scalar) -> Put {
        if let Some(previous) = self.entries.get(&key).copied() {
            let slot = self
                .slots
                .iter()
                .position(|s| s.occupied && s.key == key)
                .unwrap();
            self.entries.insert(key, value);
            self.slots[slot].value = Some(value);
            self.revision += 1;
            return Put::Replaced { slot, previous };
        }
        let cap = self.slots.len();
        if self.entries.len() == cap {
            return Put::Full { key, value };
        }
        let home = (word(key) % cap as u64) as usize;
        let slot = (0..cap)
            .map(|d| (home + d) % cap)
            .find(|&i| !self.slots[i].occupied)
            .unwrap();
        self.slots[slot] = Slot {
            occupied: true,
            key,
            value: Some(value),
        };
        self.entries.insert(key, value);
        self.revision += 1;
        Put::Inserted { slot }
    }
    fn remove(&mut self, key: Scalar) -> Option<Scalar> {
        let old = self.entries.remove(&key)?;
        let slot = self
            .slots
            .iter()
            .position(|s| s.occupied && s.key == key)
            .unwrap();
        self.slots[slot].occupied = false;
        self.revision += 1;
        Some(old)
    }
    fn grow(&mut self, cap: usize) {
        let mut new = Self::new(self.key, self.value, cap);
        for s in &self.slots {
            if s.occupied {
                assert!(matches!(
                    new.put(s.key, s.value.unwrap()),
                    Put::Inserted { .. }
                ));
            }
        }
        assert_eq!(new.entries, self.entries);
        new.revision = self.revision + 1;
        *self = new;
    }
    fn compare(&self, store: &Store, place: usize, identity: u64, shape: CollectionType) {
        store.check().unwrap();
        let s = store.snapshot().unwrap();
        let owner = s.owners.iter().find(|o| o.place == place).unwrap();
        assert_eq!(owner.identity, identity);
        assert_eq!(owner.collection, shape);
        assert_eq!(owner.slots, self.slots);
        assert_eq!(owner.len, self.entries.len());
        assert_eq!(owner.revision, self.revision);
        assert_eq!(owner.backing.is_some(), !self.slots.is_empty());
        for key in values(self.key) {
            assert_eq!(
                store.get(place, key).unwrap(),
                self.entries.get(&key).copied()
            );
        }
    }
}
fn reserve(store: &mut Store, oracle: &mut Oracle, cap: usize, response: ReserveResponse) {
    let before = store.snapshot().unwrap();
    let got = store.try_reserve(0, cap as u64, Some(response)).unwrap();
    match response {
        Available => {
            oracle.grow(cap);
            assert_eq!(
                got,
                GrowthResult {
                    outcome: Growth::Grown,
                    consumed: true
                }
            );
        }
        Denied => {
            assert_eq!(
                got,
                GrowthResult {
                    outcome: Growth::AllocationDenied,
                    consumed: true
                }
            );
            assert_eq!(store.snapshot().unwrap(), before);
        }
    }
}

#[test]
fn all_scalar_map_type_pairs_and_allocation_histories_match_independent_typed_oracle() {
    let mut histories = 0;
    for k in KINDS {
        for v in KINDS {
            for mask in 0..8 {
                let shape = CollectionType::Map { key: k, value: v };
                let mut store = Store::new(limits()).unwrap();
                let identity = store.create(0, shape).unwrap();
                let mut oracle = Oracle::new(k, v, 0);
                let keys = values(k);
                let vals = values(v);
                let choices = [4, 2, 1].map(|bit| if mask & bit == 0 { Denied } else { Available });
                assert_eq!(
                    store.put(0, keys[0], vals[0]).unwrap(),
                    oracle.put(keys[0], vals[0])
                );
                assert_eq!(store.get(0, keys[0]).unwrap(), None);
                reserve(&mut store, &mut oracle, 2, choices[0]);
                for (i, key) in keys.iter().copied().enumerate() {
                    let value = vals[i % vals.len()];
                    assert_eq!(store.put(0, key, value).unwrap(), oracle.put(key, value));
                    oracle.compare(&store, 0, identity, shape);
                }
                assert_eq!(
                    store.put(0, keys[0], *vals.last().unwrap()).unwrap(),
                    oracle.put(keys[0], *vals.last().unwrap())
                );
                assert_eq!(store.remove(0, keys[0]).unwrap(), oracle.remove(keys[0]));
                assert_eq!(store.remove(0, keys[0]).unwrap(), None);
                oracle.compare(&store, 0, identity, shape);
                reserve(&mut store, &mut oracle, 5, choices[1]);
                for (i, key) in keys.iter().copied().enumerate().rev() {
                    let value = vals[(i + 1) % vals.len()];
                    assert_eq!(store.put(0, key, value).unwrap(), oracle.put(key, value));
                }
                reserve(&mut store, &mut oracle, 7, choices[2]);
                oracle.compare(&store, 0, identity, shape);
                let before = store.snapshot().unwrap();
                assert_eq!(
                    store.try_reserve(0, 0, None),
                    Ok(GrowthResult {
                        outcome: Growth::AlreadySufficient,
                        consumed: false
                    })
                );
                assert_eq!(store.snapshot().unwrap(), before);
                let loan = store.borrow(0, 1, LoanMode::Shared).unwrap();
                let mut cursor = store.cursor(1).unwrap();
                let mut actual = BTreeMap::new();
                while let Some(item) = store.next(&mut cursor).unwrap() {
                    let Item::Map { key, value } = item else {
                        panic!("wrong cursor collection")
                    };
                    assert!(actual.insert(key, value).is_none());
                }
                assert_eq!(actual, oracle.entries);
                assert_eq!(store.next(&mut cursor), Ok(None));
                store.end_loan(1).unwrap();
                assert_eq!(store.next(&mut cursor), Err(RawError::StaleCursor.into()));
                store.move_owner(0, 2).unwrap();
                oracle.compare(&store, 2, identity, shape);
                store.drop_owner(2).unwrap();
                let snapshot = store.snapshot().unwrap();
                assert!(snapshot.owners.is_empty());
                assert_eq!(snapshot.retired_owners, vec![identity]);
                assert_eq!(snapshot.ended_loans, vec![loan]);
                assert_eq!(snapshot.witnesses, vec![(identity, shape)]);
                histories += 1;
            }
        }
    }
    assert_eq!(histories, 128);
}

#[test]
fn type_witness_is_owner_identity_and_wrong_types_never_mutate() {
    let a = CollectionType::Map {
        key: ScalarKind::Bool,
        value: ScalarKind::I16,
    };
    let b = CollectionType::Map {
        key: ScalarKind::U8,
        value: ScalarKind::U64,
    };
    let mut s = Store::new(limits()).unwrap();
    let ida = s.create(0, a).unwrap();
    let idb = s.create(1, b).unwrap();
    s.try_reserve(0, 2, Some(Available)).unwrap();
    s.try_reserve(1, 2, Some(Available)).unwrap();
    s.put(0, Scalar::Bool(true), Scalar::I16(-1)).unwrap();
    s.put(1, Scalar::U8(1), Scalar::U64(65_535)).unwrap();
    let before = s.snapshot().unwrap();
    assert!(matches!(
        s.put(0, Scalar::U8(1), Scalar::I16(-1)),
        Err(Error::WrongScalar {
            expected: ScalarKind::Bool,
            actual: ScalarKind::U8
        })
    ));
    assert!(matches!(
        s.put(0, Scalar::Bool(true), Scalar::U64(65_535)),
        Err(Error::WrongScalar { .. })
    ));
    assert!(matches!(
        s.get(1, Scalar::Bool(true)),
        Err(Error::WrongScalar { .. })
    ));
    assert!(matches!(
        s.remove(1, Scalar::Bool(true)),
        Err(Error::WrongScalar { .. })
    ));
    assert_eq!(
        s.set_contains(0, Scalar::Bool(true)),
        Err(Error::WrongCollection)
    );
    assert_eq!(s.create(0, b), Err(RawError::OccupiedPlace.into()));
    assert_eq!(s.snapshot().unwrap(), before);
    s.move_owner(0, 4).unwrap();
    let after = s.snapshot().unwrap();
    assert_eq!(
        after.owners.iter().find(|o| o.place == 4).unwrap().identity,
        ida
    );
    assert_eq!(
        after
            .owners
            .iter()
            .find(|o| o.place == 4)
            .unwrap()
            .collection,
        a
    );
    assert_eq!(
        after.owners.iter().find(|o| o.place == 1),
        before.owners.iter().find(|o| o.place == 1)
    );
    assert_eq!(s.get(4, Scalar::Bool(true)), Ok(Some(Scalar::I16(-1))));
    assert_eq!(s.get(1, Scalar::U8(1)), Ok(Some(Scalar::U64(65_535))));
    s.borrow(4, 5, LoanMode::Exclusive).unwrap();
    let before = s.snapshot().unwrap();
    assert_eq!(
        s.get(4, Scalar::Bool(true)),
        Err(RawError::Permission.into())
    );
    assert!(matches!(
        s.put(5, Scalar::U8(1), Scalar::I16(1)),
        Err(Error::WrongScalar { .. })
    ));
    assert_eq!(
        s.try_reserve(5, 4, Some(Denied)),
        Ok(GrowthResult {
            outcome: Growth::AllocationDenied,
            consumed: true
        })
    );
    assert_eq!(s.snapshot().unwrap(), before);
    assert!(matches!(
        s.put(5, Scalar::Bool(true), Scalar::I16(7)),
        Ok(Put::Replaced {
            previous: Scalar::I16(-1),
            ..
        })
    ));
    s.end_loan(5).unwrap();
    s.drop_owner(4).unwrap();
    let idnew = s.create(0, b).unwrap();
    assert_ne!(idnew, ida);
    let final_snapshot = s.snapshot().unwrap();
    assert_eq!(
        final_snapshot.witnesses,
        vec![(ida, a), (idb, b), (idnew, b)]
    );
    assert_eq!(final_snapshot.retired_owners, vec![ida]);
    assert_eq!(s.get(0, Scalar::U8(1)), Ok(None));
}

#[test]
fn set_facade_reuses_owner_store_and_duplicate_write_requires_exact_permission() {
    let mut s = Store::new(limits()).unwrap();
    let shape = CollectionType::Set {
        key: ScalarKind::I16,
    };
    s.create(0, shape).unwrap();
    assert_eq!(
        s.set_insert(0, Scalar::I16(-1)),
        Ok(SetPut::Full {
            key: Scalar::I16(-1)
        })
    );
    s.try_reserve(0, 3, Some(Available)).unwrap();
    let mut oracle = BTreeSet::new();
    for key in [Scalar::I16(-1), Scalar::I16(0), Scalar::I16(i16::MIN)] {
        assert!(matches!(s.set_insert(0, key), Ok(SetPut::Inserted { .. })));
        assert!(oracle.insert(key));
    }
    let old = s.snapshot().unwrap();
    assert_eq!(s.set_insert(0, Scalar::I16(-1)), Ok(SetPut::AlreadyPresent));
    assert_eq!(
        s.set_insert(0, Scalar::I16(1)),
        Ok(SetPut::Full {
            key: Scalar::I16(1)
        })
    );
    assert_eq!(
        s.try_reserve(0, 7, Some(Denied)),
        Ok(GrowthResult {
            outcome: Growth::AllocationDenied,
            consumed: true
        })
    );
    assert_eq!(s.get(0, Scalar::I16(-1)), Err(Error::WrongCollection));
    assert_eq!(
        s.put(0, Scalar::I16(-1), Scalar::U64(0)),
        Err(Error::WrongCollection)
    );
    assert_eq!(s.snapshot().unwrap(), old);
    assert_eq!(s.set_remove(0, Scalar::I16(0)), Ok(true));
    oracle.remove(&Scalar::I16(0));
    let old = s.snapshot().unwrap();
    assert_eq!(s.set_remove(0, Scalar::I16(0)), Ok(false));
    assert_eq!(s.snapshot().unwrap(), old);
    s.try_reserve(0, 7, Some(Available)).unwrap();
    assert!(matches!(
        s.set_insert(0, Scalar::I16(1)),
        Ok(SetPut::Inserted { .. })
    ));
    oracle.insert(Scalar::I16(1));
    for key in [
        Scalar::I16(-1),
        Scalar::I16(0),
        Scalar::I16(i16::MIN),
        Scalar::I16(1),
    ] {
        assert_eq!(s.set_contains(0, key), Ok(oracle.contains(&key)));
    }
    assert!(
        s.snapshot().unwrap().owners[0]
            .slots
            .iter()
            .all(|slot| slot.value.is_none())
    );
    s.borrow(0, 1, LoanMode::Shared).unwrap();
    let frozen = s.snapshot().unwrap();
    // Both duplicate/no-op and insertion must require mutation authority.
    assert_eq!(
        s.set_insert(1, Scalar::I16(-1)),
        Err(RawError::Permission.into())
    );
    assert_eq!(
        s.set_insert(0, Scalar::I16(-1)),
        Err(RawError::Permission.into())
    );
    assert_eq!(
        s.set_remove(1, Scalar::I16(0)),
        Err(RawError::Permission.into())
    );
    assert_eq!(s.snapshot().unwrap(), frozen);
    let mut cursor = s.cursor(1).unwrap();
    let mut actual = BTreeSet::new();
    while let Some(item) = s.next(&mut cursor).unwrap() {
        let Item::Set { key } = item else {
            panic!("exposed set neutral value")
        };
        assert!(actual.insert(key));
    }
    assert_eq!(actual, oracle);
    // Numerically identical owner/place/loan counters in another store are
    // not cursor authority, even with the same collection type and contents.
    let mut foreign = Store::new(limits()).unwrap();
    foreign.create(0, shape).unwrap();
    foreign.try_reserve(0, 7, Some(Available)).unwrap();
    for key in &oracle {
        foreign.set_insert(0, *key).unwrap();
    }
    foreign.borrow(0, 1, LoanMode::Shared).unwrap();
    assert_eq!(foreign.next(&mut cursor), Err(RawError::StaleCursor.into()));
    s.end_loan(1).unwrap();
    s.borrow(0, 1, LoanMode::Shared).unwrap();
    assert_eq!(s.next(&mut cursor), Err(RawError::StaleCursor.into()));
    s.end_loan(1).unwrap();
    s.drop_owner(0).unwrap();
    assert!(s.snapshot().unwrap().owners.is_empty());
}

#[test]
fn every_set_key_domain_and_rehash_backing_preserve_exact_witness() {
    for key_kind in KINDS {
        let shape = CollectionType::Set { key: key_kind };
        let mut s = Store::new(limits()).unwrap();
        let id = s.create(0, shape).unwrap();
        // Independent unrelated map also owns a real backing in this model.
        let peer = CollectionType::Map {
            key: ScalarKind::U8,
            value: ScalarKind::U64,
        };
        s.create(1, peer).unwrap();
        s.try_reserve(1, 2, Some(Available)).unwrap();
        s.put(1, Scalar::U8(0), Scalar::U64(u64::MAX)).unwrap();
        s.try_reserve(0, 1, Some(Available)).unwrap();
        let keys = values(key_kind);
        let mut oracle = BTreeSet::new();
        for key in &keys {
            let result = s.set_insert(0, *key).unwrap();
            if oracle.is_empty() {
                assert!(matches!(result, SetPut::Inserted { .. }));
                oracle.insert(*key);
            } else {
                assert_eq!(result, SetPut::Full { key: *key });
            }
        }
        let old = s.snapshot().unwrap();
        let old_owner = old.owners.iter().find(|o| o.place == 0).unwrap();
        assert_eq!(s.set_insert(0, keys[0]), Ok(SetPut::AlreadyPresent));
        assert_eq!(s.snapshot().unwrap(), old);
        assert_eq!(
            s.try_reserve(0, 8, None),
            Err(RawError::MissingResponse.into())
        );
        assert_eq!(s.snapshot().unwrap(), old);
        assert_eq!(
            s.try_reserve(0, 8, Some(Denied)),
            Ok(GrowthResult {
                outcome: Growth::AllocationDenied,
                consumed: true
            })
        );
        assert_eq!(s.snapshot().unwrap(), old);
        assert_eq!(
            s.try_reserve(0, 8, Some(Available)),
            Ok(GrowthResult {
                outcome: Growth::Grown,
                consumed: true
            })
        );
        let grown = s.snapshot().unwrap();
        let new_owner = grown.owners.iter().find(|o| o.place == 0).unwrap();
        assert_eq!(new_owner.identity, id);
        assert_eq!(new_owner.collection, shape);
        assert_ne!(new_owner.backing, old_owner.backing);
        assert_eq!(new_owner.backing, Some(old.next_backing));
        assert_eq!(grown.next_backing, old.next_backing + 1);
        assert_eq!(grown.retired_backings, vec![old_owner.backing.unwrap()]);
        assert_eq!(
            grown.owners.iter().find(|o| o.place == 1),
            old.owners.iter().find(|o| o.place == 1)
        );
        for key in keys.iter().copied() {
            let was = oracle.contains(&key);
            let outcome = s.set_insert(0, key).unwrap();
            assert_eq!(matches!(outcome, SetPut::AlreadyPresent), was);
            oracle.insert(key);
        }
        for key in &keys {
            assert_eq!(s.set_contains(0, *key), Ok(oracle.contains(key)));
        }
        let old = s.snapshot().unwrap();
        assert_eq!(
            s.try_reserve(0, u64::MAX, Some(Denied)),
            Ok(GrowthResult {
                outcome: Growth::CapacityOverflow,
                consumed: false
            })
        );
        assert_eq!(s.snapshot().unwrap(), old);
        for key in keys.iter().copied() {
            assert_eq!(s.set_remove(0, key), Ok(oracle.remove(&key)));
        }
        assert_eq!(s.snapshot().unwrap().owners[0].len, 0);
        s.drop_owner(0).unwrap();
        s.drop_owner(1).unwrap();
        assert!(s.snapshot().unwrap().owners.is_empty());
    }
}

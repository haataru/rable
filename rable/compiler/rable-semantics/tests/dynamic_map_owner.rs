//! Independent associative and physical-slot oracle. No generated process,
//! actual allocator schedule, source compiler or x86 observation.
use rable_mir::owned_sequence::LoanMode;
use rable_semantics::dynamic_map_reference::{
    Entry, Error, Growth, GrowthResult, Limits, OwnerSnapshot, Put, Snapshot, Store,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::collections::BTreeMap;

fn limits() -> Limits {
    Limits {
        table_slots: 512,
        live_and_temporary_slots: 2048,
        owners: 8,
        loans: 8,
        generations: 1024,
    }
}
fn owner(s: &Snapshot, place: usize) -> &OwnerSnapshot {
    s.owners.iter().find(|t| t.place == place).unwrap()
}
fn unchanged<T: std::fmt::Debug + PartialEq>(
    s: &mut Store,
    expected: T,
    f: impl FnOnce(&mut Store) -> T,
) {
    let before = s.snapshot();
    assert_eq!(f(s), expected);
    assert_eq!(s.snapshot(), before);
    s.check().unwrap();
}

/// The map itself is the independent logical oracle. Physical placement is
/// independently modeled using modular offsets instead of two range scans.
#[derive(Clone, Debug)]
struct Oracle {
    values: BTreeMap<u64, u64>,
    physical: Vec<Option<u64>>,
    lanes: Vec<(u64, u64)>,
    revision: u64,
}
impl Oracle {
    fn new(cap: usize) -> Self {
        Self {
            values: BTreeMap::new(),
            physical: vec![None; cap],
            lanes: vec![(0, 0); cap],
            revision: 0,
        }
    }
    fn cap(&self) -> usize {
        self.physical.len()
    }
    fn put(&mut self, key: u64, value: u64) -> Put {
        if let Some(previous) = self.values.get(&key).copied() {
            let slot = self.physical.iter().position(|k| *k == Some(key)).unwrap();
            self.values.insert(key, value);
            self.lanes[slot] = (key, value);
            self.revision += 1;
            return Put::Replaced { slot, previous };
        }
        if self.values.len() == self.cap() {
            return Put::Full { key, value };
        }
        let cap = self.cap();
        let start = (key % cap as u64) as usize;
        let slot = (0..cap)
            .map(|d| (start + d) % cap)
            .find(|&i| self.physical[i].is_none())
            .unwrap();
        self.values.insert(key, value);
        self.physical[slot] = Some(key);
        self.lanes[slot] = (key, value);
        self.revision += 1;
        Put::Inserted { slot }
    }
    fn remove(&mut self, key: u64) -> Option<u64> {
        let old = self.values.remove(&key)?;
        let slot = self.physical.iter().position(|k| *k == Some(key)).unwrap();
        self.physical[slot] = None;
        self.revision += 1;
        Some(old)
    }
    fn grow(&mut self, cap: usize) {
        assert!(cap > self.cap());
        let mut next = Self::new(cap);
        for key in self.physical.iter().flatten() {
            assert!(matches!(
                next.put(*key, self.values[key]),
                Put::Inserted { .. }
            ));
        }
        assert_eq!(next.values, self.values);
        next.revision = self.revision + 1;
        *self = next;
    }
    fn entries(&self) -> Vec<Entry> {
        self.physical
            .iter()
            .zip(&self.lanes)
            .map(|(slot, &(key, value))| Entry {
                occupied: slot.is_some(),
                key,
                value,
            })
            .collect()
    }
    fn compare(&self, s: &Store, place: usize, identity: u64) {
        let snap = s.snapshot();
        let t = owner(&snap, place);
        assert_eq!(t.identity, identity);
        assert_eq!(t.initialized, self.entries());
        assert_eq!(t.len, self.values.len());
        assert_eq!(t.revision, self.revision);
        assert_eq!(t.backing.is_none(), self.cap() == 0);
        s.check().unwrap();
    }
}
fn put(s: &mut Store, o: &mut Oracle, place: usize, id: u64, key: u64, value: u64) {
    let before = s.snapshot();
    let expected = o.put(key, value);
    assert_eq!(s.put(place, key, value), Ok(expected));
    if matches!(expected, Put::Full { .. }) {
        assert_eq!(s.snapshot(), before);
    }
    o.compare(s, place, id);
}
fn remove(s: &mut Store, o: &mut Oracle, place: usize, id: u64, key: u64) {
    let before = s.snapshot();
    let expected = o.remove(key);
    assert_eq!(s.remove(place, key), Ok(expected));
    if expected.is_none() {
        assert_eq!(s.snapshot(), before);
    }
    o.compare(s, place, id);
}
fn grow(s: &mut Store, o: &mut Oracle, place: usize, id: u64, cap: usize, choice: R) {
    let before = s.snapshot();
    let old = owner(&before, place);
    let expected = match choice {
        R::Denied => Growth::AllocationDenied,
        R::Available => Growth::Grown,
    };
    assert_eq!(
        s.try_reserve(place, cap as u64, Some(choice)),
        Ok(GrowthResult {
            outcome: expected,
            consumed: true
        })
    );
    let after = s.snapshot();
    if choice == R::Denied {
        assert_eq!(after, before);
    } else {
        o.grow(cap);
        let new = owner(&after, place);
        assert_eq!(new.identity, old.identity);
        assert_eq!(new.backing, Some(before.next_backing));
        assert_eq!(after.next_backing, before.next_backing + 1);
        let mut retired = before.retired_backings.clone();
        if let Some(old) = old.backing {
            retired.push(old);
            retired.sort_unstable();
        }
        assert_eq!(after.retired_backings, retired);
        for peer in before.owners.iter().filter(|t| t.place != place) {
            assert_eq!(owner(&after, peer.place), peer);
        }
        assert_eq!(after.retired_owners, before.retired_owners);
        assert_eq!(after.loans, before.loans);
        assert_eq!(after.next_owner, before.next_owner);
        assert_eq!(after.next_loan, before.next_loan);
    }
    o.compare(s, place, id);
}

#[test]
fn dynamic_capacity_rehash_exact_membership_and_independent_physical_oracle() {
    // All full binary response vectors for three growth attempts, starting
    // in both empty and initialized tables of different logical capacities.
    for initial in [0, 1, 3, 7] {
        for mask in 0..8 {
            let mut s = Store::new(limits()).unwrap();
            let id = s.create(0).unwrap();
            let peer = s.create(1).unwrap();
            let mut o = Oracle::new(0);
            let mut p = Oracle::new(0);
            grow(&mut s, &mut p, 1, peer, 5, R::Available);
            put(&mut s, &mut p, 1, peer, u64::MAX, 0);
            put(&mut s, &mut p, 1, peer, 0, u64::MAX);
            if initial > 0 {
                grow(&mut s, &mut o, 0, id, initial, R::Available);
            }
            // Force collisions against each current modulus, including wrapping
            // from the last slot, maximal keys and values, and repeated keys.
            for stage in 0..3 {
                let cap = o.cap().max(1) as u64;
                for i in 0..(stage * 15 + 10) {
                    put(
                        &mut s,
                        &mut o,
                        0,
                        id,
                        cap - 1 + cap * i as u64,
                        u64::MAX - i as u64,
                    );
                }
                put(&mut s, &mut o, 0, id, u64::MAX, 0);
                put(&mut s, &mut o, 0, id, 0, u64::MAX);
                let key = cap - 1;
                put(&mut s, &mut o, 0, id, key, 42);
                remove(&mut s, &mut o, 0, id, key);
                remove(&mut s, &mut o, 0, id, key);
                for (&key, &value) in &o.values {
                    assert_eq!(s.get(0, key), Ok(Some(value)));
                }
                assert_eq!(s.get(0, cap - 1), Ok(None));
                let target = [11, 37, 257][stage];
                let choice = if mask & (1 << stage) == 0 {
                    R::Denied
                } else {
                    R::Available
                };
                unchanged(&mut s, Err(Error::MissingResponse), |s| {
                    s.try_reserve(0, target as u64, None)
                });
                grow(&mut s, &mut o, 0, id, target, choice);
                p.compare(&s, 1, peer);
            }
            let before = s.snapshot();
            let backing = owner(&before, 0).backing;
            s.drop_owner(0).unwrap();
            let after = s.snapshot();
            assert_eq!(after.retired_owners, [id]);
            assert!(backing.is_none_or(|b| after.retired_backings.contains(&b)));
            p.compare(&s, 1, peer);
            s.drop_owner(1).unwrap();
            let end = s.snapshot();
            assert!(end.owners.is_empty());
            assert_eq!(end.retired_owners, [id, peer]);
            assert_eq!(end.retired_backings.len() as u64, end.next_backing);
            s.check().unwrap();
        }
    }
}

#[test]
fn modeled_denial_overflow_and_resource_horizon_never_conflate() {
    let mut s = Store::new(Limits {
        table_slots: 32,
        live_and_temporary_slots: 24,
        ..limits()
    })
    .unwrap();
    s.create(0).unwrap();
    s.create(1).unwrap();
    for place in [0, 1] {
        assert_eq!(
            s.try_reserve(place, 8, Some(R::Available)).unwrap().outcome,
            Growth::Grown
        );
    }
    unchanged(
        &mut s,
        Ok(GrowthResult {
            outcome: Growth::AlreadySufficient,
            consumed: false,
        }),
        |s| s.try_reserve(0, 8, Some(R::Denied)),
    );
    unchanged(
        &mut s,
        Ok(GrowthResult {
            outcome: Growth::CapacityOverflow,
            consumed: false,
        }),
        |s| s.try_reserve(0, u64::MAX, None),
    );
    unchanged(&mut s, Err(Error::OutsideProfile), |s| {
        s.try_reserve(0, 33, Some(R::Denied))
    });
    // Final 12+8 would fit; temporary old8+peer8+new12 must not.
    unchanged(&mut s, Err(Error::OutsideProfile), |s| {
        s.try_reserve(0, 12, Some(R::Available))
    });
    s.drop_owner(1).unwrap();
    unchanged(
        &mut s,
        Ok(GrowthResult {
            outcome: Growth::AllocationDenied,
            consumed: true,
        }),
        |s| s.try_reserve(0, 12, Some(R::Denied)),
    );
    unchanged(&mut s, Err(Error::MissingResponse), |s| {
        s.try_reserve(0, 12, None)
    });
    assert_eq!(
        s.try_reserve(0, 12, Some(R::Available)).unwrap().outcome,
        Growth::Grown
    );
    s.drop_owner(0).unwrap();
    unchanged(&mut s, Err(Error::UnknownPlace), |s| s.drop_owner(0));
}

#[test]
fn shared_cursor_and_exclusive_rehash_preserve_exact_owner_and_peer() {
    let mut s = Store::new(limits()).unwrap();
    let id = s.create(0).unwrap();
    let peer = s.create(1).unwrap();
    let mut o = Oracle::new(0);
    let mut p = Oracle::new(0);
    grow(&mut s, &mut o, 0, id, 8, R::Available);
    grow(&mut s, &mut p, 1, peer, 3, R::Available);
    for key in [7, 15, 23, 31, 39, 47, u64::MAX, 0] {
        put(&mut s, &mut o, 0, id, key, key.wrapping_mul(3));
    }
    put(&mut s, &mut p, 1, peer, 7, 88);
    let first = s.borrow(0, 10, LoanMode::Shared).unwrap();
    let second = s.borrow(0, 11, LoanMode::Shared).unwrap();
    assert_ne!(first, second);
    assert_eq!(s.get(0, 7), Err(Error::Permission));
    assert_eq!(s.get(10, 7), Ok(Some(21)));
    unchanged(&mut s, Err(Error::Permission), |s| s.put(10, 7, 1));
    unchanged(&mut s, Err(Error::Permission), |s| s.remove(11, 7));
    unchanged(&mut s, Err(Error::Permission), |s| {
        s.try_reserve(10, 17, Some(R::Available))
    });
    unchanged(&mut s, Err(Error::Permission), |s| s.move_owner(0, 20));
    unchanged(&mut s, Err(Error::Permission), |s| s.drop_owner(0));
    unchanged(&mut s, Err(Error::Permission), |s| {
        s.borrow(10, 12, LoanMode::Shared)
    });
    unchanged(&mut s, Err(Error::Permission), |s| {
        s.borrow(0, 12, LoanMode::Exclusive)
    });
    let mut cursor = s.cursor(10).unwrap();
    let mut iter = BTreeMap::new();
    while let Some((key, value)) = s.next(&mut cursor).unwrap() {
        assert!(iter.insert(key, value).is_none());
    }
    assert_eq!(iter, o.values);
    assert_eq!(s.next(&mut cursor), Ok(None));
    s.end_loan(10).unwrap();
    assert_eq!(s.next(&mut cursor), Err(Error::StaleCursor));
    let later = s.borrow(0, 10, LoanMode::Shared).unwrap();
    assert_ne!(later, first);
    assert_eq!(s.next(&mut cursor), Err(Error::StaleCursor));
    s.end_loan(10).unwrap();
    s.end_loan(11).unwrap();
    // Exclusive whole-table borrow can mutate and rehash but cannot move or
    // drop the owner and cannot share/forward another loan.
    let exclusive = s.borrow(0, 12, LoanMode::Exclusive).unwrap();
    assert!(s.cursor(12).is_err());
    unchanged(&mut s, Err(Error::Permission), |s| {
        s.borrow(0, 13, LoanMode::Shared)
    });
    unchanged(&mut s, Err(Error::Permission), |s| s.move_owner(12, 13));
    unchanged(&mut s, Err(Error::Permission), |s| s.drop_owner(12));
    unchanged(
        &mut s,
        Ok(GrowthResult {
            outcome: Growth::AllocationDenied,
            consumed: true,
        }),
        |s| s.try_reserve(12, 37, Some(R::Denied)),
    );
    let before = s.snapshot();
    assert_eq!(
        s.try_reserve(12, 37, Some(R::Available)).unwrap().outcome,
        Growth::Grown
    );
    o.grow(37);
    assert_eq!(s.snapshot().loans, before.loans);
    o.compare(&s, 0, id);
    p.compare(&s, 1, peer);
    assert_eq!(s.put(12, 7, 99), Ok(o.put(7, 99)));
    assert_eq!(s.remove(12, 15), Ok(o.remove(15)));
    s.end_loan(12).unwrap();
    assert!(s.snapshot().ended_loans.contains(&exclusive));
    assert_eq!(s.get(0, 7), Ok(Some(99)));
    assert_eq!(s.get(0, 15), Ok(None));
    let prior = owner(&s.snapshot(), 0).clone();
    s.move_owner(0, 20).unwrap();
    let mut expected = prior;
    expected.place = 20;
    assert_eq!(owner(&s.snapshot(), 20), &expected);
    o.compare(&s, 20, id);
    assert_eq!(s.get(0, 7), Err(Error::UnknownPlace));
    assert_ne!(s.create(0).unwrap(), id);
    s.drop_owner(0).unwrap();
    s.drop_owner(20).unwrap();
    s.drop_owner(1).unwrap();
    s.check().unwrap();
    let end = s.snapshot();
    assert!(end.loans.is_empty() && end.owners.is_empty());
    assert_eq!(end.retired_owners.len() as u64, end.next_owner);
    assert_eq!(end.retired_backings.len() as u64, end.next_backing);
    assert_eq!(end.ended_loans.len() as u64, end.next_loan);
}

#[test]
fn generation_and_role_bounds_cannot_create_aliases_or_retire_twice() {
    let mut s = Store::new(Limits {
        owners: 1,
        loans: 1,
        generations: 2,
        ..limits()
    })
    .unwrap();
    let id = s.create(0).unwrap();
    unchanged(&mut s, Err(Error::OccupiedPlace), |s| s.create(0));
    unchanged(&mut s, Err(Error::OutsideProfile), |s| s.create(1));
    assert_eq!(
        s.try_reserve(0, 5, Some(R::Available)).unwrap().outcome,
        Growth::Grown
    );
    assert_eq!(
        s.try_reserve(0, 10, Some(R::Available)).unwrap().outcome,
        Growth::Grown
    );
    unchanged(&mut s, Err(Error::OutsideProfile), |s| {
        s.try_reserve(0, 11, Some(R::Available))
    });
    s.borrow(0, 2, LoanMode::Shared).unwrap();
    unchanged(&mut s, Err(Error::OutsideProfile), |s| {
        s.borrow(0, 3, LoanMode::Shared)
    });
    s.end_loan(2).unwrap();
    s.borrow(0, 2, LoanMode::Shared).unwrap();
    s.end_loan(2).unwrap();
    unchanged(&mut s, Err(Error::OutsideProfile), |s| {
        s.borrow(0, 2, LoanMode::Shared)
    });
    s.drop_owner(0).unwrap();
    let fresh = s.create(0).unwrap();
    assert_ne!(id, fresh);
    s.drop_owner(0).unwrap();
    unchanged(&mut s, Err(Error::OutsideProfile), |s| s.create(0));
    s.check().unwrap();
}

#[test]
fn foreign_store_cursor_rejected_even_with_equal_numeric_ids_and_revision() {
    fn make(values: [u64; 2]) -> Store {
        let mut store = Store::new(limits()).unwrap();
        store.create(0).unwrap();
        store.try_reserve(0, 4, Some(R::Available)).unwrap();
        store.put(0, 1, values[0]).unwrap();
        store.put(0, 3, values[1]).unwrap();
        store.borrow(0, 10, LoanMode::Shared).unwrap();
        store
    }
    let a = make([42, 43]);
    let b = make([91, 92]);
    let equivalent = make([42, 43]);
    let a_before = a.snapshot();
    let b_before = b.snapshot();
    // Equal observation labels or even equal complete value snapshots do
    // not give permission over another independent Store instance.
    assert_eq!(a_before.loans, b_before.loans);
    let ta = owner(&a_before, 0);
    let tb = owner(&b_before, 0);
    assert_eq!(
        (ta.identity, ta.backing, ta.revision),
        (tb.identity, tb.backing, tb.revision)
    );
    assert_ne!(ta.initialized, tb.initialized);
    assert_eq!(a_before, equivalent.snapshot());
    let mut cursor = a.cursor(10).unwrap();
    assert_eq!(b.next(&mut cursor), Err(Error::StaleCursor));
    assert_eq!(equivalent.next(&mut cursor), Err(Error::StaleCursor));
    assert_eq!(a.next(&mut cursor), Ok(Some((1, 42))));
    assert_eq!(b.next(&mut cursor), Err(Error::StaleCursor));
    assert_eq!(a.next(&mut cursor), Ok(Some((3, 43))));
    assert_eq!(a.next(&mut cursor), Ok(None));
    assert_eq!(a.snapshot(), a_before);
    assert_eq!(b.snapshot(), b_before);
    // While an old cursor survives, a newly created store cannot reuse the
    // instance token, even with the same logical owner and loan IDs.
    drop(a);
    let recreated = make([42, 43]);
    assert_eq!(recreated.next(&mut cursor), Err(Error::StaleCursor));
}

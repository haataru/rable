use rable_mir::resource_program::{MAX_CAPACITY, MAX_LIVE_OWNERS, MAX_LOCALS, MAX_PARAMS};
use rable_semantics::resource_descriptors::{
    Binding, Error, Place, Reservation, ReserveResult, Role, Table,
};

fn place(frame: u64, local: usize) -> Place {
    Place { frame, local }
}

fn atomic<T: std::fmt::Debug + PartialEq>(
    table: &mut Table,
    expected: Error,
    f: impl FnOnce(&mut Table) -> Result<T, Error>,
) {
    let before = table.clone();
    assert_eq!(f(table), Err(expected));
    assert_eq!(*table, before);
    assert!(table.well_formed());
}

fn reserve(success: bool, used_response: bool) -> ReserveResult {
    ReserveResult {
        success,
        used_response,
    }
}

#[test]
fn four_live_empty_descriptors_generations_and_reuse() {
    let mut table = Table::new();
    let epoch = table.epoch();
    let ids: Vec<_> = (0..MAX_LIVE_OWNERS)
        .map(|local| table.create(place(0, local)).unwrap())
        .collect();
    for (i, id) in ids.iter().enumerate() {
        let snapshot = table.observe(*id).unwrap();
        assert_eq!(snapshot.binding, Binding::Local(place(0, i)));
        assert_eq!(snapshot.capacity, 0);
        assert!(snapshot.bytes.is_empty());
        assert!(snapshot.loans.is_empty());
        assert!(id.is_fresh_since(epoch));
        assert!(!ids[..i].contains(id));
    }
    assert_eq!(table.live_count(), 4);
    assert_eq!(table.capacity_sum(), 0);
    atomic(&mut table, Error::TableFull, |t| t.create(place(0, 4)));
    atomic(&mut table, Error::Occupied, |t| t.create(place(0, 1)));
    atomic(&mut table, Error::InvalidPlace, |t| {
        t.create(place(0, MAX_LOCALS))
    });
    let marker = table.epoch();
    assert_eq!(table.drop_owner(place(0, 1)), Ok(ids[1]));
    assert!(table.observe(ids[1]).is_none());
    let fresh = table.create(place(0, 1)).unwrap();
    assert!(fresh.is_fresh_since(marker));
    assert!(!ids[1].is_fresh_since(marker));
    assert!(!ids.contains(&fresh));
    assert!(table.observe(ids[1]).is_none());
    for id in [ids[0], ids[2], ids[3], fresh] {
        assert!(table.observe(id).is_some());
    }
    assert!(table.well_formed());
    // Each invocation starts a separate empty logical context.
    let other = Table::new();
    assert_eq!(other.live_count(), 0);
    assert_eq!(other.capacity_sum(), 0);
}

#[test]
fn exact_growth_denial_prefix_noop_full_and_peer_frames() {
    let mut table = Table::new();
    let own = place(0, 0);
    let id = table.create(own).unwrap();
    let peer = table.create(place(0, 1)).unwrap();
    let peer_snapshot = table.observe(peer).unwrap();
    let empty = table.clone();
    assert_eq!(
        table.reserve_to(own, 0, Reservation::Denied),
        Ok(reserve(true, false))
    );
    assert_eq!(table.push(own, 9), Ok(false));
    assert_eq!(table.at(own, 0), Err(Error::IndexOutsidePrefix));
    assert_eq!(table, empty);
    for bound in [MAX_CAPACITY + 1, u64::MAX] {
        atomic(&mut table, Error::OutsideProfile, |t| {
            t.reserve_to(own, bound, Reservation::Available)
        });
    }
    for cap in [1, 63, 64] {
        let before = table.clone();
        let old = table.observe(id).unwrap();
        assert_eq!(
            table.reserve_to(own, cap, Reservation::Denied),
            Ok(reserve(false, true))
        );
        assert_eq!(table, before);
        assert_eq!(
            table.reserve_to(own, cap, Reservation::Available),
            Ok(reserve(true, true))
        );
        let grown = table.observe(id).unwrap();
        assert_eq!(grown.capacity, cap);
        assert_eq!(grown.bytes, old.bytes);
        let before = table.clone();
        assert_eq!(
            table.reserve_to(own, cap - 1, Reservation::Denied),
            Ok(reserve(true, false))
        );
        assert_eq!(table, before);
        while table.len(own).unwrap() < cap {
            let at = table.len(own).unwrap();
            assert_eq!(table.at(own, at), Err(Error::IndexOutsidePrefix));
            assert_eq!(table.push(own, at as u8), Ok(true));
            assert_eq!(table.at(own, at), Ok(at as u8));
        }
        let full = table.clone();
        assert_eq!(table.push(own, 255), Ok(false));
        assert_eq!(table, full);
        assert_eq!(table.at(own, u64::MAX), Err(Error::IndexOutsidePrefix));
        assert_eq!(table.observe(peer).unwrap(), peer_snapshot);
        assert_eq!(table.capacity_sum(), cap);
        assert!(table.well_formed());
    }
    assert_eq!(
        table.observe(id).unwrap().bytes,
        (0..64).collect::<Vec<u8>>()
    );
}

#[test]
fn shared_aliases_suspend_owner_and_never_grant_write() {
    let mut table = Table::new();
    let owner = place(0, 0);
    let id = table.create(owner).unwrap();
    table.reserve_to(owner, 1, Reservation::Available).unwrap();
    table.push(owner, 29).unwrap();
    let a = place(1, 0);
    let b = place(1, 1);
    assert_eq!(table.borrow(owner, a, Role::Shared), Ok(id));
    assert_eq!(table.borrow(owner, b, Role::Shared), Ok(id));
    assert_eq!(table.len(a), Ok(1));
    assert_eq!(table.at(b, 0), Ok(29));
    assert_eq!(table.identity(owner), Some(id));
    assert_eq!(table.identity(a), Some(id));
    assert_eq!(table.identity(b), Some(id));
    assert_eq!(table.local_bindings(0), 1);
    assert_eq!(table.local_bindings(1), 2);
    assert_eq!(table.len(owner), Err(Error::SuspendedOwner));
    atomic(&mut table, Error::ReadOnly, |t| t.push(a, 2));
    atomic(&mut table, Error::ReadOnly, |t| {
        t.reserve_to(b, 2, Reservation::Denied)
    });
    atomic(&mut table, Error::BorrowConflict, |t| {
        t.borrow(owner, place(1, 2), Role::Exclusive)
    });
    atomic(&mut table, Error::BorrowConflict, |t| {
        t.borrow(owner, place(2, 0), Role::Shared)
    });
    atomic(&mut table, Error::WrongRole, |t| {
        t.borrow(a, place(2, 0), Role::Shared)
    });
    atomic(&mut table, Error::SuspendedOwner, |t| {
        t.transfer(owner, place(0, 1))
    });
    atomic(&mut table, Error::SuspendedOwner, |t| t.begin_return(owner));
    atomic(&mut table, Error::SuspendedOwner, |t| t.drop_owner(owner));
    assert_eq!(table.end_borrow(a), Ok(id));
    assert_eq!(table.len(owner), Err(Error::SuspendedOwner));
    assert_eq!(table.at(b, 0), Ok(29));
    assert_eq!(table.end_borrow(b), Ok(id));
    assert_eq!(table.local_bindings(1), 0);
    assert_eq!(table.at(owner, 0), Ok(29));
    assert_eq!(table.identity(a), None);
    atomic(&mut table, Error::UnknownPlace, |t| t.end_borrow(a));
}

#[test]
fn exact_loan_limit_and_exclusive_mutation_in_same_descriptor() {
    let mut table = Table::new();
    let owner = place(0, 0);
    let id = table.create(owner).unwrap();
    let peer = table.create(place(0, 1)).unwrap();
    let peer_snapshot = table.observe(peer).unwrap();
    for i in 0..MAX_PARAMS {
        table.borrow(owner, place(1, i), Role::Shared).unwrap();
    }
    atomic(&mut table, Error::LoanLimit, |t| {
        t.borrow(owner, place(1, MAX_PARAMS), Role::Shared)
    });
    for i in (0..MAX_PARAMS).rev() {
        table.end_borrow(place(1, i)).unwrap();
    }
    let borrower = place(2, 0);
    table.borrow(owner, borrower, Role::Exclusive).unwrap();
    atomic(&mut table, Error::BorrowConflict, |t| {
        t.borrow(owner, place(2, 1), Role::Shared)
    });
    atomic(&mut table, Error::WrongRole, |t| t.drop_owner(borrower));
    atomic(&mut table, Error::WrongRole, |t| t.begin_return(borrower));
    assert_eq!(
        table.reserve_to(borrower, 3, Reservation::Available),
        Ok(reserve(true, true))
    );
    assert_eq!(table.push(borrower, 255), Ok(true));
    assert_eq!(table.push(borrower, 0), Ok(true));
    assert_eq!(table.end_borrow(borrower), Ok(id));
    assert_eq!(table.identity(owner), Some(id));
    assert_eq!(table.capacity(owner), Ok(3));
    assert_eq!(table.len(owner), Ok(2));
    assert_eq!(table.at(owner, 0), Ok(255));
    assert_eq!(table.at(owner, 1), Ok(0));
    assert_eq!(table.observe(peer).unwrap(), peer_snapshot);
    assert!(table.well_formed());
}

#[test]
fn take_move_and_return_packet_preserve_identity_across_frames() {
    let mut table = Table::new();
    let original = place(0, 0);
    let id = table.create(original).unwrap();
    let marker = table.epoch();
    let peer = place(0, 1);
    let peer_id = table.create(peer).unwrap();
    let peer_before = table.observe(peer_id).unwrap();
    assert!(!id.is_fresh_since(marker));
    assert!(peer_id.is_fresh_since(marker));

    assert_eq!(table.transfer(original, place(1, 0)), Ok(id));
    assert_eq!(table.len(original), Err(Error::UnknownPlace));
    assert_eq!(table.transfer(place(1, 0), place(2, 0)), Ok(id));
    assert_eq!(table.transfer(place(2, 0), place(2, 1)), Ok(id));
    table
        .reserve_to(place(2, 1), 1, Reservation::Available)
        .unwrap();
    table.push(place(2, 1), 42).unwrap();
    assert_eq!(table.begin_return(place(2, 1)), Ok(id));
    assert!(table.has_pending_return(2));
    assert_eq!(table.local_bindings(2), 0);
    assert_eq!(table.observe(id).unwrap().binding, Binding::Returning(2));
    atomic(&mut table, Error::WrongRole, |t| {
        t.accept_return(2, place(2, 2))
    });
    atomic(&mut table, Error::MissingReturn, |t| {
        t.accept_return(3, place(1, 1))
    });
    atomic(&mut table, Error::Occupied, |t| t.accept_return(2, peer));

    assert_eq!(table.accept_return(2, place(1, 1)), Ok(id));
    assert!(!table.has_pending_return(2));
    assert_eq!(table.begin_return(place(1, 1)), Ok(id));
    let dest = place(0, 2);
    assert_eq!(table.accept_return(1, dest), Ok(id));
    assert_eq!(table.len(original), Err(Error::UnknownPlace));
    assert_eq!(table.at(dest, 0), Ok(42));
    assert_eq!(table.observe(peer_id).unwrap(), peer_before);

    let returned = table.drop_owner(dest).unwrap();
    assert_eq!(returned, id);
    assert!(table.observe(returned).is_none());
    let fresh = table.create(original).unwrap();
    assert_ne!(fresh, returned);
    assert!(fresh.is_fresh_since(marker));
    assert!(table.observe(returned).is_none());
    assert!(table.well_formed());
}

#[test]
fn return_packet_uniqueness_and_fresh_result() {
    let mut table = Table::new();
    let old_marker = table.epoch();
    let a = table.create(place(1, 0)).unwrap();
    let b = table.create(place(1, 1)).unwrap();
    assert!(a.is_fresh_since(old_marker));
    assert!(b.is_fresh_since(old_marker));
    assert_eq!(table.begin_return(place(1, 0)), Ok(a));
    atomic(&mut table, Error::PendingReturn, |t| {
        t.begin_return(place(1, 1))
    });
    assert_eq!(table.local_bindings(1), 1);
    table.drop_owner(place(1, 1)).unwrap();
    assert_eq!(table.local_bindings(1), 0);
    assert_eq!(table.accept_return(1, place(0, 0)), Ok(a));
    assert_eq!(table.len(place(0, 0)), Ok(0));
    assert_eq!(table.live_count(), 1);
    assert!(table.observe(b).is_none());
    assert!(table.well_formed());
}

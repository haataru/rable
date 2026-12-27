//! Independent typed Map cursor state and physical ascending scan tests.
//! No native emitted object or host process is used.
use rable_mir::{heap_map_graph::lower_map_iterator_source, owned_sequence::LoanMode};
use rable_semantics::{
    dynamic_map_reference::Error as RawError,
    heap_map_reference::Event,
    map_iterator_footprint::{
        Completion, IteratorResult, Outcome, Scalar as S, evaluate, mappings,
    },
    resource_reference::ReserveResponse as R,
    typed_map_reference as typed,
};

const SOURCE: &str = r#"
#[verified] fn main()->i16 effects [Alloc] ensures {result==cast::<i16>(0) || result==cast::<i16>(-32768)} {
    let mut m:HashMap<u8,i16> = map_empty();
    let mut p:HashMap<bool,u64> = map_empty();
    let grow:MapReserveResult = map_try_reserve(&mut m,4);
    let a:MapPutResult<i16> = map_put(&mut m,cast::<u8>(3),cast::<i16>(-1));
    let b:MapPutResult<i16> = map_put(&mut m,cast::<u8>(7),cast::<i16>(-32768));
    let d:MapPutResult<i16> = map_put(&mut m,cast::<u8>(11),cast::<i16>(0));
    let removed:MapLookupResult<i16> = map_remove(&mut m,cast::<u8>(3));
    let mut c:MapCursor<u8,i16> = map_iter_begin(&m);
    let n1:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let peer_grow:MapReserveResult = map_try_reserve(&mut p,2);
    let peer_put:MapPutResult<u64> = map_put(&mut p,true,cast::<u64>(17));
    let n2:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let n3:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let n4:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let peer_get:MapLookupResult<u64> = map_get(&p,true);
    map_iter_end(c);
    let refill:MapPutResult<i16> = map_put(&mut m,cast::<u8>(15),cast::<i16>(55));
    let mut d2:MapCursor<u8,i16> = map_iter_begin(&m);
    let d1n:MapIterResult<u8,i16> = map_iter_next(&mut d2);
    let d2n:MapIterResult<u8,i16> = map_iter_next(&mut d2);
    let d3n:MapIterResult<u8,i16> = map_iter_next(&mut d2);
    let d4n:MapIterResult<u8,i16> = map_iter_next(&mut d2);
    map_iter_end(d2);
    map_drop(m);
    map_drop(p);
    return n1.value;
}
"#;
fn lane(backing: u64, offset: u64, value: u64) -> Event {
    Event::Lane {
        backing,
        offset,
        value,
        write: false,
    }
}
fn item(outcome: Outcome) -> (bool, S, S) {
    let Outcome::Result {
        result:
            IteratorResult::Next {
                present,
                key,
                value,
            },
        ..
    } = outcome
    else {
        panic!("expected iterator result");
    };
    (present, key, value)
}
const ROWS: [[R; 2]; 4] = [
    [R::Denied, R::Denied],
    [R::Denied, R::Available],
    [R::Available, R::Denied],
    [R::Available, R::Available],
];

#[test]
fn exact_ascending_slots_peer_mutation_reactivation_and_short_active_loan() {
    let graph = lower_map_iterator_source(SOURCE).unwrap();
    for responses in ROWS {
        let ev = evaluate(&graph, &responses).unwrap();
        let steps = &ev.steps;
        let mapped = responses[0] == R::Available;
        assert_eq!(
            ev.completion,
            Completion::Returned(S::I16(if mapped { i16::MIN } else { 0 }))
        );
        assert_eq!(ev.allocations_consumed, 2);
        let begin = steps[7].cursor_after.unwrap();
        assert_eq!(
            (
                begin.cursor,
                begin.holder,
                begin.owner,
                begin.loan,
                begin.position
            ),
            (0, 2, 0, 0, 0)
        );
        assert_eq!(steps[7].before.owners, steps[7].after.owners);
        assert!(steps[7].events.is_empty());
        assert_eq!(steps[8].before, steps[8].after);
        if mapped {
            assert_eq!(item(steps[8].outcome), (true, S::U8(7), S::I16(i16::MIN)));
            assert_eq!(
                steps[8].events,
                [lane(0, 0, 1), lane(0, 8, 7), lane(0, 16, 32768)]
            );
            assert_eq!(steps[8].cursor_after.unwrap().position, 1);
            assert_eq!(item(steps[11].outcome), (true, S::U8(11), S::I16(0)));
            assert_eq!(
                steps[11].events,
                [lane(0, 24, 1), lane(0, 32, 11), lane(0, 40, 0)]
            );
            // slot2 is vacant, slot3 contains removed key3 and stale -1;
            // neither key nor value lane is read as a logical member.
            assert_eq!(steps[12].events, [lane(0, 48, 0), lane(0, 72, 0)]);
            let stale = &steps[12].before.owners[0].slots[3];
            assert!(!stale.occupied);
            assert_eq!(stale.key, S::U8(3));
            assert_eq!(stale.value, Some(S::I16(-1)));
            assert_eq!(steps[12].cursor_after.unwrap().position, 4);
            let bytes = &mappings(&steps[12].before).unwrap()[0].bytes;
            assert_eq!(bytes[72..80], [0; 8]);
            assert_eq!(bytes[80..88], 3u64.to_le_bytes());
            assert_eq!(bytes[88..96], 65535u64.to_le_bytes());
        } else {
            assert_eq!(item(steps[8].outcome), (false, S::U8(0), S::I16(0)));
            assert!(steps[8].events.is_empty());
        }
        assert_eq!(item(steps[12].outcome), (false, S::U8(0), S::I16(0)));
        assert_eq!(item(steps[13].outcome), (false, S::U8(0), S::I16(0)));
        assert!(steps[13].events.is_empty());
        // Independent peer reserve/put/get cannot move or mutate lender
        // storage or cursor position, regardless of denied/available peer.
        for i in [9, 10, 14] {
            assert_eq!(steps[i].before.owners[0], steps[i].after.owners[0]);
            assert_eq!(steps[i].cursor_before, steps[i].cursor_after);
        }
        assert_eq!(steps[15].cursor_before.unwrap().loan, 0);
        assert_eq!(steps[15].cursor_after, None);
        assert_eq!(steps[15].before.owners, steps[15].after.owners);
        let again = steps[17].cursor_after.unwrap();
        assert_eq!(
            (again.cursor, again.holder, again.loan, again.position),
            (1, 3, 1, 0)
        );
        assert_eq!(again.identity, begin.identity);
        assert_eq!(again.backing, begin.backing);
        if mapped {
            assert_eq!(again.revision, begin.revision + 1);
            assert_eq!(item(steps[18].outcome), (true, S::U8(7), S::I16(i16::MIN)));
            assert_eq!(item(steps[19].outcome), (true, S::U8(11), S::I16(0)));
            assert_eq!(item(steps[20].outcome), (true, S::U8(15), S::I16(55)));
            assert_eq!(
                steps[20].events,
                [
                    lane(0, 48, 0),
                    lane(0, 72, 1),
                    lane(0, 80, 15),
                    lane(0, 88, 55)
                ]
            );
        }
        assert_eq!(item(steps[21].outcome), (false, S::U8(0), S::I16(0)));
        assert!(steps[21].events.is_empty());
        assert!(ev.final_state.owners.is_empty());
        assert!(ev.final_state.loans.is_empty());
        assert_eq!(ev.final_state.ended_loans, [0, 1]);
        assert_eq!(ev.final_cursor, None);
        for (n, site) in [(0, 2), (1, 9)] {
            let partial = evaluate(&graph, &responses[..n]).unwrap();
            assert_eq!(
                partial.completion,
                Completion::MissingResponse {
                    site,
                    owner: n,
                    target: if n == 0 { 4 } else { 2 }
                }
            );
            assert_eq!(partial.steps, ev.steps[..site]);
            assert_eq!(partial.allocations_consumed, n);
            if n == 1 {
                assert_eq!(partial.final_cursor, steps[8].cursor_after);
                assert_eq!(partial.final_state, steps[8].after);
                assert_eq!(partial.final_state.loans.len(), 1);
            } else {
                assert_eq!(partial.final_cursor, None);
            }
        }
    }
}

#[test]
fn sparse_last_slot_maximum_ten_lanes_and_repeated_eof() {
    let mut source = String::from(
        r#"
#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false} {
    let mut m:HashMap<u8,i16> = map_empty();
    let grow:MapReserveResult = map_try_reserve(&mut m,8);
    let a:MapPutResult<i16> = map_put(&mut m,cast::<u8>(7),cast::<i16>(-1));
    let mut c:MapCursor<u8,i16> = map_iter_begin(&m);
"#,
    );
    for i in 0..10 {
        source.push_str(&format!(
            "let n{i}:MapIterResult<u8,i16> = map_iter_next(&mut c);\n"
        ));
    }
    source.push_str("map_iter_end(c); map_drop(m); return n9.present; }");
    let graph = lower_map_iterator_source(&source).unwrap();
    let ev = evaluate(&graph, &[R::Available]).unwrap();
    let first = &ev.steps[4];
    assert_eq!(item(first.outcome), (true, S::U8(7), S::I16(-1)));
    let mut wanted = (0..7).map(|i| lane(0, i * 24, 0)).collect::<Vec<_>>();
    wanted.extend([lane(0, 168, 1), lane(0, 176, 7), lane(0, 184, 65535)]);
    assert_eq!(first.events, wanted);
    assert_eq!(first.events.len() * 8, 80);
    assert_eq!(first.cursor_after.unwrap().position, 8);
    for step in &ev.steps[5..14] {
        assert_eq!(item(step.outcome), (false, S::U8(0), S::I16(0)));
        assert!(step.events.is_empty());
        assert_eq!(step.cursor_after.unwrap().position, 8);
    }
    assert_eq!(ev.completion, Completion::Returned(S::Bool(false)));
    let denied = evaluate(&graph, &[R::Denied]).unwrap();
    for step in &denied.steps[4..14] {
        assert!(step.events.is_empty());
        assert_eq!(step.cursor_after.unwrap().position, 0);
    }
}

#[test]
fn full_table_yields_each_physical_member_exactly_once_and_eof() {
    let mut source = String::from(
        "#[verified] fn main()->bool effects [Alloc] ensures {result==false} { let mut m:HashMap<u8,i16> = map_empty(); let grow:MapReserveResult=map_try_reserve(&mut m,8);\n",
    );
    for i in 0..8 {
        source.push_str(&format!(
            "let p{i}:MapPutResult<i16> = map_put(&mut m,cast::<u8>({i}),cast::<i16>({}));\n",
            i as i16 - 4
        ));
    }
    source.push_str("let mut c:MapCursor<u8,i16> = map_iter_begin(&m);\n");
    for i in 0..10 {
        source.push_str(&format!(
            "let n{i}:MapIterResult<u8,i16> = map_iter_next(&mut c);\n"
        ));
    }
    source.push_str("map_iter_end(c); map_drop(m); return n9.present; }");
    let graph = lower_map_iterator_source(&source).unwrap();
    let ev = evaluate(&graph, &[R::Available]).unwrap();
    for (i, s) in ev.steps[11..19].iter().enumerate() {
        assert_eq!(
            item(s.outcome),
            (true, S::U8(i as u8), S::I16(i as i16 - 4))
        );
        assert_eq!(s.events.len(), 3);
        assert_eq!(s.cursor_after.unwrap().position, i + 1);
        assert_eq!(s.before, s.after);
    }
    for s in &ev.steps[19..21] {
        assert_eq!(item(s.outcome), (false, S::U8(0), S::I16(0)));
        assert!(s.events.is_empty());
    }
    assert_eq!(ev.completion, Completion::Returned(S::Bool(false)));
}

#[test]
fn invalid_lender_access_reuse_and_result_shapes_reject_before_execution() {
    for statement in [
        "let bad:MapReserveResult = map_try_reserve(&mut m,0);",
        "let bad:MapLookupResult<i16> = map_get(&m,cast::<u8>(7));",
        "let bad:MapPutResult<i16> = map_put(&mut m,cast::<u8>(7),cast::<i16>(0));",
        "let bad:MapLookupResult<i16> = map_remove(&mut m,cast::<u8>(7));",
        "let mut bad:HashMap<u8,i16> = m;",
        "map_drop(m);",
    ] {
        let invalid = SOURCE.replace(
            "let n1:MapIterResult<u8,i16>",
            &format!("{statement}\nlet n1:MapIterResult<u8,i16>"),
        );
        assert!(lower_map_iterator_source(&invalid).is_err());
    }
    let invalid = SOURCE.replace(
        "map_iter_end(c);",
        "map_iter_end(c); let stale:MapIterResult<u8,i16> = map_iter_next(&mut c);",
    );
    assert!(lower_map_iterator_source(&invalid).is_err());
    let invalid = SOURCE.replace(
        "MapIterResult<u8,i16> = map_iter_next(&mut c)",
        "MapIterResult<bool,i16> = map_iter_next(&mut c)",
    );
    assert!(lower_map_iterator_source(&invalid).is_err());
    let invalid = SOURCE.replace("return n1.value;", "return n1.present;");
    assert!(lower_map_iterator_source(&invalid).is_err());
}

#[test]
fn opaque_typed_cursor_rejects_foreign_store_and_stale_reborrow() {
    use typed::{CollectionType, Limits, ScalarKind};
    let limits = Limits {
        table_slots: 8,
        live_and_temporary_slots: 24,
        owners: 2,
        loans: 1,
        generations: 32,
    };
    let make = |value| {
        let mut store = typed::Store::new(limits).unwrap();
        store
            .create(
                0,
                CollectionType::Map {
                    key: ScalarKind::U8,
                    value: ScalarKind::I16,
                },
            )
            .unwrap();
        store.try_reserve(0, 2, Some(R::Available)).unwrap();
        store.put(0, S::U8(1), S::I16(value)).unwrap();
        store.borrow(0, 1, LoanMode::Shared).unwrap();
        store
    };
    let mut left = make(-1);
    let right = make(9);
    let mut cursor = left.cursor(1).unwrap();
    assert_eq!(
        right.next(&mut cursor),
        Err(typed::Error::Store(RawError::StaleCursor))
    );
    assert_eq!(
        left.next(&mut cursor),
        Ok(Some(typed::Item::Map {
            key: S::U8(1),
            value: S::I16(-1)
        }))
    );
    assert_eq!(left.next(&mut cursor), Ok(None));
    left.end_loan(1).unwrap();
    left.borrow(0, 1, LoanMode::Shared).unwrap();
    assert_eq!(
        left.next(&mut cursor),
        Err(typed::Error::Store(RawError::StaleCursor))
    );
    assert_eq!(
        left.get(0, S::U8(1)),
        Err(typed::Error::Store(RawError::Permission))
    );
    assert_eq!(
        left.try_reserve(0, 0, None),
        Err(typed::Error::Store(RawError::Permission))
    );
    let mut fresh = left.cursor(1).unwrap();
    assert_eq!(
        left.next(&mut fresh),
        Ok(Some(typed::Item::Map {
            key: S::U8(1),
            value: S::I16(-1)
        }))
    );
}

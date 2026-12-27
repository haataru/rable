use rable_logic::heap_map_proof::{
    SetCompletion, SetProofError, SetProofOutcome, SetProofResult, verify_set,
};
use rable_mir::typed_map_scalar::{CollectionType, Scalar};
use rable_semantics::{
    heap_map_reference::Event,
    resource_reference::ReserveResponse::{Available, Denied},
};

#[test]
fn all_four_key_kinds_prove_duplicate_is_read_only() {
    for (name, literal, key) in [
        ("bool", "true", Scalar::Bool(true)),
        ("u8", "cast::<u8>(255)", Scalar::U8(255)),
        ("i16", "cast::<i16>(-32768)", Scalar::I16(i16::MIN)),
        (
            "u64",
            "cast::<u64>(18446744073709551615)",
            Scalar::U64(u64::MAX),
        ),
    ] {
        let source = format!(
            r#"#[verified] fn main()->bool effects [Alloc] ensures {{ result==true || result==false }} {{
            let mut s:HashSet<{name}> = set_empty();
            let r:SetReserveResult = set_try_reserve(&mut s,2);
            let p:SetInsertResult = set_insert(&mut s,{literal});
            let duplicate:SetInsertResult = set_insert(&mut s,{literal});
            let c:SetContains = set_contains(&s,{literal});
            let d:SetRemove = set_remove(&mut s,{literal});
            set_drop(s);
            return d.removed;
        }}"#
        );
        let proof = verify_set(&source).unwrap();
        assert_eq!(proof.graph().source(), source);
        assert_eq!(
            proof.graph().owner_types(),
            [CollectionType::Set { key: key.kind() }]
        );
        assert_eq!(proof.histories().len(), 3);
        assert_eq!(proof.references().len(), 3);
        let missing = &proof.histories()[0];
        assert_eq!(
            missing.completion,
            SetCompletion::MissingResponse {
                site: 1,
                owner: 0,
                target: 2
            }
        );
        assert_eq!(missing.final_state.owners[0].slots.len(), 0);
        let ok = &proof.histories()[1];
        assert_eq!(ok.responses, [Available]);
        assert_eq!(ok.completion, SetCompletion::Returned(Scalar::Bool(true)));
        let duplicate = &ok.steps[3];
        assert_eq!(
            duplicate.outcome,
            SetProofOutcome::Result {
                dest: 2,
                result: SetProofResult::InsertStatus(1)
            }
        );
        assert_eq!(duplicate.before, duplicate.after);
        assert!(!duplicate.events.is_empty());
        assert!(
            duplicate
                .events
                .iter()
                .all(|e| matches!(e, Event::Lane { write: false, .. }))
        );
        let removed = &ok.steps[5];
        let stale = removed.after.owners[0]
            .slots
            .iter()
            .find(|s| s.key == key)
            .unwrap();
        assert!(!stale.occupied && stale.value.is_none());
        let no = &proof.histories()[2];
        assert_eq!(no.responses, [Denied]);
        assert_eq!(no.completion, SetCompletion::Returned(Scalar::Bool(false)));
        assert_eq!(
            no.steps[3].outcome,
            SetProofOutcome::Result {
                dest: 2,
                result: SetProofResult::InsertStatus(2)
            }
        );
        assert_eq!(no.steps[3].before, no.steps[3].after);
    }
}

const PEER: &str = r#"
#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false} {
    let mut s:HashSet<i16> = set_empty();
    let mut p:HashSet<bool> = set_empty();
    let r:SetReserveResult = set_try_reserve(&mut s,2);
    let other:SetReserveResult = set_try_reserve(&mut p,2);
    let i:SetInsertResult = set_insert(&mut s,cast::<i16>(-1));
    let j:SetInsertResult = set_insert(&mut s,cast::<i16>(1));
    let peer_insert:SetInsertResult = set_insert(&mut p,true);
    let full:SetInsertResult = set_insert(&mut s,cast::<i16>(3));
    let duplicate:SetInsertResult = set_insert(&mut s,cast::<i16>(1));
    let hole:SetRemove = set_remove(&mut s,cast::<i16>(-1));
    let still:SetContains = set_contains(&s,cast::<i16>(1));
    let grow:SetReserveResult = set_try_reserve(&mut s,8);
    let mut moved:HashSet<i16> = s;
    let check:SetContains = set_contains(&moved,cast::<i16>(1));
    set_drop(p);
    set_drop(moved);
    return check.present;
}
"#;
#[test]
fn collision_wrap_hole_rehash_and_peer_exact_all_histories() {
    let proof = verify_set(PEER).unwrap();
    assert_eq!(proof.histories().len(), 15);
    assert_eq!(proof.references().len(), 15);
    assert_eq!(
        proof
            .histories()
            .iter()
            .filter(|h| matches!(h.completion, SetCompletion::Returned(_)))
            .count(),
        8
    );
    for h in proof.histories().iter().filter(|h| h.responses.len() == 3) {
        assert_eq!(
            h.completion,
            SetCompletion::Returned(Scalar::Bool(h.responses[0] == Available))
        );
    }
    let normal = proof
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Available])
        .unwrap();
    let before = &normal.steps[8].before;
    assert_eq!(before.owners[0].slots[1].key, Scalar::I16(-1));
    assert_eq!(before.owners[0].slots[0].key, Scalar::I16(1));
    assert_eq!(
        normal.steps[7].outcome,
        SetProofOutcome::Result {
            dest: 5,
            result: SetProofResult::InsertStatus(2)
        }
    );
    let duplicate = &normal.steps[8];
    assert_eq!(duplicate.before, duplicate.after);
    assert_eq!(
        normal.steps[9].after.owners[0].slots[1].key,
        Scalar::I16(-1)
    );
    assert!(!normal.steps[9].after.owners[0].slots[1].occupied);
    assert_eq!(
        normal.steps[10].outcome,
        SetProofOutcome::Result {
            dest: 8,
            result: SetProofResult::ContainsPresent(true)
        }
    );
    let grow = &normal.steps[11];
    assert_eq!(grow.before.owners[1], grow.after.owners[1]);
    assert_eq!(grow.after.owners[0].slots.len(), 8);
    assert_ne!(grow.before.owners[0].backing, grow.after.owners[0].backing);
    assert_eq!(grow.after.owners[0].slots[1].key, Scalar::I16(1));
    assert!(grow.after.owners[0].slots.iter().all(|s| s.value.is_none()));
    assert!(normal.final_state.owners.is_empty());
    assert_eq!(normal.final_state.witnesses.len(), 2);
    let denied = proof
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Denied])
        .unwrap();
    assert_eq!(denied.steps[11].before, denied.steps[11].after);
}

#[test]
fn false_contract_or_untyped_set_operation_rejected() {
    let false_contract = PEER.replace("result==true || result==false", "result==false");
    assert!(matches!(
        verify_set(&false_contract),
        Err(SetProofError::Refuted {
            returned: Scalar::Bool(true),
            ..
        })
    ));
    for invalid in [
        PEER.replace("HashSet<i16> = s", "HashSet<u64> = s"),
        PEER.replace("cast::<i16>(-1)", "cast::<u64>(65535)"),
        PEER.replace("&mut s,8", "&mut s,16"),
        PEER.replace("return check.present", "return check.removed"),
        PEER.replace("set_drop(p);", ""),
    ] {
        assert!(matches!(
            verify_set(&invalid),
            Err(SetProofError::Projection(_))
        ));
    }
}

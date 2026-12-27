use rable_logic::heap_map_proof::{TypedCompletion, TypedProofError, verify, verify_typed};
use rable_mir::{
    heap_map_graph::TypedResultKind,
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};
use rable_semantics::resource_reference::ReserveResponse::{Available, Denied};

const SHAPES: [(&str, ScalarKind, &str, &str, Scalar, Scalar); 4] = [
    (
        "bool",
        ScalarKind::Bool,
        "true",
        "false",
        Scalar::Bool(true),
        Scalar::Bool(false),
    ),
    (
        "u8",
        ScalarKind::U8,
        "cast::<u8>(255)",
        "cast::<u8>(0)",
        Scalar::U8(255),
        Scalar::U8(0),
    ),
    (
        "i16",
        ScalarKind::I16,
        "cast::<i16>(-32768)",
        "cast::<i16>(0)",
        Scalar::I16(-32768),
        Scalar::I16(0),
    ),
    (
        "u64",
        ScalarKind::U64,
        "cast::<u64>(18446744073709551615)",
        "cast::<u64>(0)",
        Scalar::U64(u64::MAX),
        Scalar::U64(0),
    ),
];

fn fixture(k: &str, v: &str, key: &str, value: &str, zero: &str) -> String {
    format!("#[verified] fn main() -> {v} effects [Alloc] ensures {{ result == {value} || result == {zero} }} {{
        let mut m: HashMap<{k}, {v}> = map_empty();
        let r: MapReserveResult = map_try_reserve(&mut m, 2);
        let p: MapPutResult<{v}> = map_put(&mut m, {key}, {value});
        let mut n: HashMap<{k}, {v}> = m;
        let g: MapLookupResult<{v}> = map_get(&n, {key});
        let d: MapLookupResult<{v}> = map_remove(&mut n, {key});
        let r2: MapReserveResult = map_try_reserve(&mut n, 4);
        let p2: MapPutResult<{v}> = map_put(&mut n, {key}, {zero});
        let r3: MapReserveResult = map_try_reserve(&mut n, 8);
        let p3: MapPutResult<{v}> = map_put(&mut n, {key}, {value});
        map_drop(n);
        return d.value;
    }}")
}

#[test]
fn exact_typed_return_and_all_full_short_schedules_for_sixteen_shapes() {
    for (k, kt, key, _, key_value, _) in SHAPES {
        for (v, vt, value, zero, true_value, zero_value) in SHAPES {
            let source = fixture(k, v, key, value, zero);
            let proof = verify_typed(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
            assert_eq!(proof.graph().source(), source);
            assert_eq!(
                proof.graph().owner_types(),
                &[CollectionType::Map { key: kt, value: vt }; 2]
            );
            assert_eq!(proof.histories().len(), 15);
            assert_eq!(proof.references().len(), 15);
            for (h, raw) in proof.histories().iter().zip(proof.references()) {
                assert_eq!(h.consumed + h.unused, h.responses.len());
                assert_eq!(h.steps.len(), raw.steps().len());
                for (p, r) in h.steps.iter().zip(raw.steps()) {
                    assert_eq!((&p.before, &p.after), (&r.before, &r.after));
                    if let Some((_, pair)) = p.result {
                        match pair.kind {
                            TypedResultKind::Reserve => assert_eq!(pair.value, None),
                            TypedResultKind::Put(t) | TypedResultKind::Lookup(t) => {
                                assert_eq!(t, vt);
                                assert_eq!(pair.value.unwrap().kind(), vt);
                            }
                        }
                    }
                }
                if let Some(removed) = h.steps.get(5)
                    && h.responses[0] == Available
                {
                    let after = &removed.after.owners[0];
                    assert_eq!(after.identity, 0);
                    assert_eq!(after.place, 1);
                    let stale = after.slots.iter().find(|s| s.key == key_value).unwrap();
                    assert!(!stale.occupied);
                    assert_eq!(stale.value, Some(true_value));
                    assert_eq!(removed.result.unwrap().1.value, Some(true_value));
                }
                match h.completion {
                    TypedCompletion::Returned(ret) => {
                        assert_eq!(
                            ret,
                            if h.responses[0] == Available {
                                true_value
                            } else {
                                zero_value
                            }
                        );
                        assert!(h.final_state.owners.is_empty());
                        assert_eq!(h.responses.len(), 3); // guaranteed growth 2,4,8
                        assert_eq!(h.final_state.retired_owners, &[0]);
                        assert_eq!(
                            h.final_state.witnesses,
                            &[(0, CollectionType::Map { key: kt, value: vt })]
                        );
                    }
                    TypedCompletion::MissingResponse {
                        site,
                        owner,
                        target,
                    } => {
                        assert_eq!(h.steps.len(), site);
                        assert_eq!(h.unused, 0);
                        assert_eq!(
                            (site, owner, target),
                            match h.responses.len() {
                                0 => (1, 0, 2),
                                1 => (6, 1, 4),
                                2 => (8, 1, 8),
                                _ => panic!("missing full allocator schedule"),
                            }
                        );
                        assert_eq!(&h.final_state, &h.steps.last().unwrap().after);
                    }
                }
            }
            assert_eq!(
                proof
                    .histories()
                    .iter()
                    .filter(|h| matches!(h.completion, TypedCompletion::Returned(_)))
                    .count(),
                8
            );
            assert!(verify(&source).is_err());
        }
    }
}

#[test]
fn status_payload_and_unused_responses_remain_distinct() {
    let source = "#[verified] fn main() -> u64 effects [Alloc] ensures { result == cast::<u64>(0) || result == cast::<u64>(1) } {
        let mut a: HashMap<i16,bool> = map_empty();
        let r: MapReserveResult = map_try_reserve(&mut a, 2);
        let q: MapReserveResult = map_try_reserve(&mut a, 2);
        let p: MapPutResult<bool> = map_put(&mut a, cast::<i16>(-1), false);
        let g: MapLookupResult<bool> = map_get(&a, cast::<i16>(-1));
        map_drop(a);
        return g.status;
    }";
    let p = verify_typed(source).unwrap();
    // A successful first growth makes the second reserve a no-op, leaving
    // a supplied second allocator answer unused and canonical false FOUND.
    let h = p
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Denied])
        .unwrap();
    assert_eq!((h.consumed, h.unused), (1, 1));
    assert_eq!(h.completion, TypedCompletion::Returned(Scalar::U64(1)));
    assert_eq!(
        h.steps[4].result.unwrap().1.value,
        Some(Scalar::Bool(false))
    );
    assert_eq!(h.steps[4].result.unwrap().1.status, 1);
    let absent = p
        .histories()
        .iter()
        .find(|h| h.responses == [Denied, Denied])
        .unwrap();
    assert_eq!(absent.completion, TypedCompletion::Returned(Scalar::U64(0)));
    assert_eq!(
        absent.steps[4].result.unwrap().1.value,
        Some(Scalar::Bool(false))
    );
    assert_eq!(absent.steps[4].result.unwrap().1.status, 0);
}

#[test]
fn false_typed_contract_is_refuted_and_type_mismatch_is_projection_error() {
    let source = fixture(
        "u8",
        "i16",
        "cast::<u8>(1)",
        "cast::<i16>(-32768)",
        "cast::<i16>(0)",
    );
    let wrong = source.replace("result == cast::<i16>(-32768) || ", "");
    let Err(TypedProofError::Refuted {
        responses,
        returned,
    }) = verify_typed(&wrong)
    else {
        panic!("false exact typed contract must refute");
    };
    assert_eq!(returned, Scalar::I16(-32768));
    assert_eq!(responses.len(), 3);
    assert_eq!(responses[0], Available);
    for changed in [
        source.replace("MapLookupResult<i16>", "MapLookupResult<u64>"),
        source.replace("HashMap<u8, i16> = m", "HashMap<bool, i16> = m"),
        source.replace("cast::<u8>(1)", "cast::<i16>(1)"),
        source.replace("cast::<i16>(-32768)", "cast::<i16>(32768)"),
        source.replace("return d.value;", "return d.status;"),
    ] {
        assert!(
            matches!(verify_typed(&changed), Err(TypedProofError::Projection(_))),
            "{changed}"
        );
    }
}

#[test]
fn same_word_peer_identity_never_changes_type_or_state() {
    let source = "#[verified] fn main() -> u8 effects [Alloc]
      ensures { result == cast::<u8>(0) || result == cast::<u8>(1) } {
        let mut a: HashMap<bool,i16> = map_empty();
        let mut b: HashMap<u8,u8> = map_empty();
        let ra: MapReserveResult = map_try_reserve(&mut a, 2);
        let rb: MapReserveResult = map_try_reserve(&mut b, 2);
        let pa: MapPutResult<i16> = map_put(&mut a, true, cast::<i16>(-1));
        let pb: MapPutResult<u8> = map_put(&mut b, cast::<u8>(1), cast::<u8>(1));
        let mut c: HashMap<bool,i16> = a;
        let da: MapLookupResult<i16> = map_remove(&mut c, true);
        let ga: MapLookupResult<i16> = map_get(&c, true);
        let gb: MapLookupResult<u8> = map_get(&b, cast::<u8>(1));
        map_drop(c); map_drop(b);
        return gb.value;
    }";
    let p = verify_typed(source).unwrap();
    assert_eq!(p.histories().len(), 7);
    for h in p.histories().iter().filter(|h| h.responses.len() == 2) {
        let a = CollectionType::Map {
            key: ScalarKind::Bool,
            value: ScalarKind::I16,
        };
        let b = CollectionType::Map {
            key: ScalarKind::U8,
            value: ScalarKind::U8,
        };
        let remove = &h.steps[7];
        assert_eq!(remove.after.witnesses, [(0, a), (1, b)]);
        let peer_before = remove
            .before
            .owners
            .iter()
            .find(|o| o.identity == 1)
            .unwrap();
        let peer_after = remove
            .after
            .owners
            .iter()
            .find(|o| o.identity == 1)
            .unwrap();
        assert_eq!(peer_before, peer_after);
        assert_eq!(
            remove
                .after
                .owners
                .iter()
                .find(|o| o.identity == 0)
                .unwrap()
                .place,
            2
        );
        assert_eq!(h.final_state.witnesses, [(0, a), (1, b)]);
        assert_eq!(
            h.completion,
            TypedCompletion::Returned(Scalar::U8(u8::from(h.responses[1] == Available)))
        );
    }
}

#[test]
fn classified_typed_false_contract_never_retries_legacy_proof() {
    use rable_logic::heap_map_proof::{
        ClassifiedMapProofError, TypedProofError, verify_classified,
    };
    let source = r#"#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(1)} {
        let mut m:HashMap<u64,u64> = map_empty();
        let r:MapReserveResult = map_try_reserve(&mut m,2);
        let p:MapPutResult<u64> = map_put(&mut m,cast::<u64>(1),cast::<u64>(3));
        let g:MapLookupResult<u64> = map_get(&m,cast::<u64>(1));
        map_drop(m);
        return g.status;
    }"#;
    assert!(matches!(
        verify_classified(source),
        Err(ClassifiedMapProofError::Typed(
            TypedProofError::Refuted { .. }
        ))
    ));
    let valid = source.replace(
        "result==cast::<u64>(1)",
        "result==cast::<u64>(0) || result==cast::<u64>(1)",
    );
    let proof = verify_classified(&valid).unwrap();
    assert_eq!(proof.typed().unwrap().graph().source(), valid);
    assert!(proof.into_legacy().is_none());
}

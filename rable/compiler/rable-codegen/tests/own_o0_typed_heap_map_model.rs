#![cfg(all(
    feature = "own-o0-typed-heap-map-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0HeapObjectRoute as Route, compile_experimental_own_typed_heap_map_linked,
    validate_experimental_own_typed_heap_map,
};
use rable_logic::heap_map_proof::verify_typed;
use rable_mir::heap_map_graph::HeapMapTier;
use rable_semantics::{
    HeapMapModelRun,
    resource_reference::ReserveResponse::{Available, Denied},
};

const REPEAT_RESERVE: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0) || result==cast::<u64>(1)} {
    let mut m:HashMap<bool,i16> = map_empty();
    let a:MapReserveResult = map_try_reserve(&mut m,2);
    let b:MapReserveResult = map_try_reserve(&mut m,2);
    let p:MapPutResult<i16> = map_put(&mut m,true,cast::<i16>(-32768));
    let q:MapPutResult<i16> = map_put(&mut m,true,cast::<i16>(-17));
    let g:MapLookupResult<i16> = map_get(&m,true);
    map_drop(m);
    return g.status;
}
"#;

#[test]
fn normal_typed_map_original_short_complete_and_incomplete_histories_without_launch() {
    let p = verify_typed(REPEAT_RESERVE).unwrap();
    let other = verify_typed(REPEAT_RESERVE).unwrap();
    let report = validate_experimental_own_typed_heap_map(&p, Route::TypedMap).unwrap();
    report.check_binding(&p, Route::TypedMap).unwrap();
    assert!(matches!(
        report.check_binding(&other, Route::TypedMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        report.check_binding(&p, Route::LegacyMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert_eq!(report.route(), Route::TypedMap);
    assert_eq!(report.tier(), HeapMapTier::Slots8);
    assert_eq!(report.reserve_bound(), 2);
    assert_eq!(report.history_counts(), (4, 1, 2));
    assert_eq!(report.normal_status(), 1);
    assert_eq!(report.runtime_correspondence_counts(), (6, 98, 96, 520, 6));
    assert_eq!(
        report.checked_statuses(),
        &[0u8, 1]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>()
    );
    assert_eq!(report.histories().len(), 7);
    for row in report.histories() {
        let expected = match row.schedule() {
            [] | [Denied] => {
                let HeapMapModelRun::MissingResponse(o) = row.outcome() else {
                    panic!("expected exact incomplete response");
                };
                assert_eq!(o.allocations_consumed, row.schedule().len());
                assert_eq!(o.site, if row.schedule().is_empty() { 1 } else { 2 });
                assert_eq!(o.requested_bytes, 48);
                continue;
            }
            [Denied, Denied] => 0,
            _ => 1,
        };
        let HeapMapModelRun::Complete(o) = row.outcome() else {
            panic!("expected actual returned history");
        };
        assert_eq!(o.elf.exit_arg, expected);
        if row.schedule() == [Available] {
            assert_eq!(o.allocations_consumed, 1);
            // Old negative i16 payload returned on replacement, encoded as
            // canonical 16-bit bits, then replaced value observed by get.
            assert_eq!(o.operations[4].result, [1, 32768]);
            assert_eq!(o.operations[5].result, [1, 65519]);
        }
    }
}

#[test]
fn normal_typed_map_zero_response_and_distinct_source_values() {
    let no_growth = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0)} {
    let mut m:HashMap<u8,bool> = map_empty();
    let r:MapReserveResult = map_try_reserve(&mut m,0);
    map_drop(m);
    return cast::<u64>(0);
}
"#;
    let p = verify_typed(no_growth).unwrap();
    let report = validate_experimental_own_typed_heap_map(&p, Route::TypedMap).unwrap();
    assert_eq!(report.history_counts(), (1, 0, 0));
    assert_eq!(report.reserve_bound(), 0);
    assert_eq!(report.normal_status(), 0);
    assert_eq!(report.runtime_correspondence_counts(), (6, 98, 96, 520, 6));
    assert_eq!(report.histories()[0].schedule(), []);
    let q = verify_typed(&REPEAT_RESERVE.replace("cast::<i16>(-17)", "cast::<i16>(-29)")).unwrap();
    let report = validate_experimental_own_typed_heap_map(&q, Route::TypedMap).unwrap();
    assert_eq!(report.history_counts(), (4, 1, 2));
    let normal = report
        .histories()
        .iter()
        .find(|r| r.schedule() == [Available, Available])
        .unwrap();
    let HeapMapModelRun::Complete(o) = normal.outcome() else {
        panic!("normal history missing")
    };
    assert_eq!(o.operations[5].result, [1, 65507]);
    assert_eq!(report.runtime_correspondence_counts(), (6, 98, 96, 520, 6));
}

#[test]
fn normal_typed_map_explicit_route_and_source_return_fail_closed() {
    let p = verify_typed(REPEAT_RESERVE).unwrap();
    for route in [Route::LegacyMap, Route::TypedSet] {
        assert!(matches!(
            validate_experimental_own_typed_heap_map(&p, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    // Existing signed payload return proof is valid, but the original own
    // typed Map8 caller accepts only status or byte exits.
    let signed = REPEAT_RESERVE
        .replace("main()->u64", "main()->i16")
        .replace(
            "result==cast::<u64>(0) || result==cast::<u64>(1)",
            "result==cast::<i16>(0) || result==cast::<i16>(-17)",
        )
        .replace("return g.status;", "return g.value;");
    let p = verify_typed(&signed).unwrap();
    assert!(matches!(
        validate_experimental_own_typed_heap_map(&p, Route::TypedMap),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn normal_typed_map_retains_distinct_linked_images_and_replays_short_histories() {
    // Both sealed sources return the same admitted status for each schedule
    // but produce different real machine code and signed map payloads.
    let p = verify_typed(REPEAT_RESERVE).unwrap();
    let q = verify_typed(&REPEAT_RESERVE.replace("cast::<i16>(-17)", "cast::<i16>(-29)")).unwrap();
    let detached = verify_typed(REPEAT_RESERVE).unwrap();
    let a = compile_experimental_own_typed_heap_map_linked(&p, Route::TypedMap).unwrap();
    let b = compile_experimental_own_typed_heap_map_linked(&q, Route::TypedMap).unwrap();
    a.check_binding(&p, Route::TypedMap).unwrap();
    b.check_binding(&q, Route::TypedMap).unwrap();
    assert!(matches!(
        a.check_binding(&detached, Route::TypedMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        a.check_binding(&q, Route::TypedMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert_eq!(a.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_eq!(b.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_ne!(a.bytes(), b.bytes());
    for r in [a.report(), b.report()] {
        assert_eq!(r.history_counts(), (4, 1, 2));
        assert_eq!(r.runtime_correspondence_counts(), (6, 98, 96, 520, 6));
        assert_eq!(r.normal_status(), 1);
    }
    for (a, b) in a.report().histories().iter().zip(b.report().histories()) {
        assert_eq!(a.schedule(), b.schedule());
        match (a.outcome(), b.outcome()) {
            (HeapMapModelRun::Complete(a), HeapMapModelRun::Complete(b)) => {
                assert_eq!(a.elf.exit_arg, b.elf.exit_arg);
                if a.elf.exit_arg == 1 {
                    assert_eq!(a.operations[5].result, [1, 65519]);
                    assert_eq!(b.operations[5].result, [1, 65507]);
                }
            }
            (HeapMapModelRun::MissingResponse(a), HeapMapModelRun::MissingResponse(b)) => {
                assert_eq!(a.site, b.site);
                assert_eq!(a.requested_bytes, b.requested_bytes);
                assert_eq!(a.allocations_consumed, b.allocations_consumed);
            }
            _ => panic!("source/decoded history classes differ"),
        }
    }
}

#[test]
fn normal_linked_typed_map8_publication_rechecks_classified_proof_route_and_never_clobbers() {
    use rable_codegen::{OwnO0PublishError, publish_experimental_own_typed_heap_map_linked};
    use rable_logic::heap_map_proof::verify_classified;
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let classified = verify_classified(REPEAT_RESERVE).unwrap();
    let detached = verify_classified(REPEAT_RESERVE).unwrap();
    let proof = classified.typed().unwrap();
    let detached = detached.typed().unwrap();
    let a = compile_experimental_own_typed_heap_map_linked(proof, Route::TypedMap).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out");
    for (p, route) in [
        (detached, Route::TypedMap),
        (proof, Route::LegacyMap),
        (proof, Route::TypedSet),
    ] {
        assert!(matches!(
            publish_experimental_own_typed_heap_map_linked(&a, p, route, &path),
            Err(OwnO0PublishError::BindingRejected(_))
        ));
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }
    publish_experimental_own_typed_heap_map_linked(&a, proof, Route::TypedMap, &path).unwrap();
    let meta = fs::symlink_metadata(&path).unwrap();
    assert_eq!(fs::read(&path).unwrap(), a.bytes());
    assert_eq!(meta.nlink(), 1);
    assert_eq!(meta.mode() & 0o500, 0o500);
    assert_eq!(meta.mode() & 0o7022, 0);
    let missing = dir.path().join("missing");
    let dangling = dir.path().join("dangling");
    symlink(&missing, &dangling).unwrap();
    for target in [&path, &dangling, &missing.join("child")] {
        assert!(matches!(
            publish_experimental_own_typed_heap_map_linked(&a, proof, Route::TypedMap, target),
            Err(OwnO0PublishError::OutputRejected(_))
        ));
    }
    let after = fs::symlink_metadata(&path).unwrap();
    assert_eq!(
        (after.dev(), after.ino(), after.mode()),
        (meta.dev(), meta.ino(), meta.mode())
    );
    assert_eq!(fs::read(&path).unwrap(), a.bytes());
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    assert!(!missing.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}

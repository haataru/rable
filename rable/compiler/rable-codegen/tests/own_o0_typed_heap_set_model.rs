#![cfg(all(
    feature = "own-o0-typed-heap-set-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0HeapObjectRoute as Route, compile_experimental_own_typed_heap_set_linked,
    validate_experimental_own_typed_heap_set,
};
use rable_logic::heap_map_proof::verify_set;
use rable_mir::heap_map_graph::HeapMapTier;
use rable_semantics::{
    HeapMapEvent, HeapMapMode, HeapMapModelRun, HeapMapOperation,
    resource_reference::ReserveResponse::{Available, Denied},
};

const REPEAT: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(1) || result==cast::<u64>(2)} {
    let mut ids:HashSet<i16> = set_empty();
    let first:SetReserveResult = set_try_reserve(&mut ids,4);
    let inserted:SetInsertResult = set_insert(&mut ids,cast::<i16>(-32768));
    let duplicate:SetInsertResult = set_insert(&mut ids,cast::<i16>(-32768));
    let retry:SetReserveResult = set_try_reserve(&mut ids,2);
    let check:SetContains = set_contains(&ids,cast::<i16>(-32768));
    set_drop(ids);
    return duplicate.status;
}
"#;

#[test]
fn normal_typed_set_short_complete_and_precise_missing_with_read_only_duplicates() {
    let p = verify_set(REPEAT).unwrap();
    let other = verify_set(REPEAT).unwrap();
    let report = validate_experimental_own_typed_heap_set(&p, Route::TypedSet).unwrap();
    report.check_binding(&p, Route::TypedSet).unwrap();
    assert!(matches!(
        report.check_binding(&other, Route::TypedSet),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert_eq!(report.route(), Route::TypedSet);
    assert_eq!(report.tier(), HeapMapTier::Slots8);
    assert_eq!(report.reserve_bound(), 2);
    assert_eq!(report.history_counts(), (4, 1, 2));
    assert_eq!(
        report.runtime_correspondence_counts(),
        (6, 98, 96, 520, 8, 6)
    );
    assert_eq!(report.normal_status(), 1);
    assert_eq!(
        report.checked_statuses(),
        &[1u8, 2]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>()
    );
    assert_eq!(report.read_only_duplicate_visits(), 3);
    for row in report.histories() {
        match row.schedule() {
            [] | [Denied] => {
                let HeapMapModelRun::MissingResponse(o) = row.outcome() else {
                    panic!("expected missing Set response")
                };
                assert_eq!(o.mode, HeapMapMode::Set);
                assert_eq!(o.site, if row.schedule().is_empty() { 1 } else { 4 });
                assert_eq!(
                    o.requested_bytes,
                    if row.schedule().is_empty() { 96 } else { 48 }
                );
                assert_eq!(o.allocations_consumed, row.schedule().len());
            }
            _ => {
                let HeapMapModelRun::Complete(o) = row.outcome() else {
                    panic!("expected complete Set history")
                };
                assert_eq!(o.mode, HeapMapMode::Set);
                assert_eq!(
                    o.elf.exit_arg,
                    if row.schedule()[0] == Available { 1 } else { 2 }
                );
                if row.schedule()[0] == Available {
                    let duplicate = &o.operations[3];
                    assert_eq!(duplicate.kind, HeapMapOperation::SetInsert);
                    assert_eq!(duplicate.args[1], 32768);
                    assert_eq!(duplicate.result, [1, 0]);
                    assert_eq!(duplicate.before, duplicate.after);
                    assert_eq!(duplicate.owners_before, duplicate.owners_after);
                    assert_eq!(duplicate.table_before, duplicate.table_after);
                    assert!(duplicate.descriptor_writes.is_empty());
                    assert!(
                        duplicate
                            .events
                            .iter()
                            .all(|e| matches!(e, HeapMapEvent::Access { write: false, .. }))
                    );
                    assert!(!duplicate.events.is_empty());
                }
            }
        }
    }
}

#[test]
fn normal_typed_set_distinct_bool_move_remove_and_zero_response_sources() {
    let source = r#"
#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false} {
    let mut flags:HashSet<bool> = set_empty();
    let reserve:SetReserveResult = set_try_reserve(&mut flags,2);
    let inserted:SetInsertResult = set_insert(&mut flags,true);
    let removed:SetRemove = set_remove(&mut flags,true);
    let absent:SetContains = set_contains(&flags,true);
    let mut moved:HashSet<bool> = flags;
    set_drop(moved);
    return removed.removed;
}
"#;
    let p = verify_set(source).unwrap();
    let report = validate_experimental_own_typed_heap_set(&p, Route::TypedSet).unwrap();
    assert_eq!(report.history_counts(), (2, 0, 1));
    assert_eq!(
        report.runtime_correspondence_counts(),
        (6, 98, 96, 520, 8, 6)
    );
    assert_eq!(report.normal_status(), 1);
    assert_eq!(report.read_only_duplicate_visits(), 0);
    for row in report.histories() {
        if row.schedule().len() == 1 {
            let HeapMapModelRun::Complete(o) = row.outcome() else {
                panic!("expected actual bool result")
            };
            assert_eq!(o.elf.exit_arg, u64::from(row.schedule() == [Available]));
            assert_eq!(o.operations[2].args[1], 1);
            assert!(o.operations.last().unwrap().owners_after.is_empty());
        }
    }

    let empty = r#"
#[verified] fn main()->bool effects [Alloc] ensures {result==false} {
    let mut s:HashSet<u64> = set_empty();
    let r:SetReserveResult = set_try_reserve(&mut s,0);
    set_drop(s);
    return false;
}
"#;
    let p = verify_set(empty).unwrap();
    let report = validate_experimental_own_typed_heap_set(&p, Route::TypedSet).unwrap();
    assert_eq!(report.reserve_bound(), 0);
    assert_eq!(report.history_counts(), (1, 0, 0));
    assert_eq!(
        report.runtime_correspondence_counts(),
        (6, 98, 96, 520, 8, 6)
    );
    assert_eq!(report.normal_status(), 0);
    assert_eq!(report.histories()[0].schedule(), []);
}

#[test]
fn normal_typed_set_explicit_route_and_invalid_source_fail_closed() {
    let p = verify_set(REPEAT).unwrap();
    for route in [Route::LegacyMap, Route::TypedMap] {
        assert!(matches!(
            validate_experimental_own_typed_heap_set(&p, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    let report = validate_experimental_own_typed_heap_set(&p, Route::TypedSet).unwrap();
    assert!(matches!(
        report.check_binding(&p, Route::TypedMap),
        Err(OwnO0Error::BindingRejected(_))
    ));
    for invalid in [
        REPEAT.replace("HashSet<i16>", "HashSet<i32>"),
        REPEAT.replace("cast::<i16>(-32768)", "cast::<u8>(0)"),
        REPEAT.replace(
            "result==cast::<u64>(1) || result==cast::<u64>(2)",
            "result==cast::<u64>(1)",
        ),
        REPEAT.replace("set_drop(ids);", ""),
    ] {
        assert!(verify_set(&invalid).is_err());
    }
}

#[test]
fn normal_typed_set_retains_distinct_linked_images_and_replays_short_histories() {
    let left = verify_set(REPEAT).unwrap();
    let right = verify_set(&REPEAT.replace("-32768", "-32767")).unwrap();
    let a = compile_experimental_own_typed_heap_set_linked(&left, Route::TypedSet).unwrap();
    let b = compile_experimental_own_typed_heap_set_linked(&right, Route::TypedSet).unwrap();
    assert!(a.bytes().starts_with(b"\x7fELF"));
    assert!(b.bytes().starts_with(b"\x7fELF"));
    assert_ne!(a.bytes(), b.bytes());
    assert_eq!(a.report().history_counts(), (4, 1, 2));
    assert_eq!(b.report().history_counts(), (4, 1, 2));
    assert_eq!(a.report().normal_status(), 1);
    assert_eq!(a.report().normal_status(), b.report().normal_status());
    assert_eq!(a.report().checked_statuses(), b.report().checked_statuses());
    assert_eq!(a.report().read_only_duplicate_visits(), 3);
    assert_eq!(
        a.report().read_only_duplicate_visits(),
        b.report().read_only_duplicate_visits()
    );
    assert_eq!(
        a.report().runtime_correspondence_counts(),
        (6, 98, 96, 520, 8, 6)
    );
    assert_eq!(
        b.report().runtime_correspondence_counts(),
        (6, 98, 96, 520, 8, 6)
    );
    let mut different_key = false;
    for (l, r) in a.report().histories().iter().zip(b.report().histories()) {
        assert_eq!(l.schedule(), r.schedule());
        match (l.outcome(), r.outcome()) {
            (HeapMapModelRun::Complete(l), HeapMapModelRun::Complete(r)) => {
                assert_eq!(l.elf.exit_arg, r.elf.exit_arg);
                if l.elf.exit_arg == 1 {
                    assert_eq!(l.operations[3].kind, HeapMapOperation::SetInsert);
                    assert_eq!(r.operations[3].kind, HeapMapOperation::SetInsert);
                    assert_eq!(l.operations[3].args[1], 32768);
                    assert_eq!(r.operations[3].args[1], 32769);
                    different_key = true;
                }
            }
            (HeapMapModelRun::MissingResponse(l), HeapMapModelRun::MissingResponse(r)) => {
                assert_eq!(l.site, r.site);
                assert_eq!(l.requested_bytes, r.requested_bytes);
            }
            _ => panic!("distinct source changed exact completion classification"),
        }
    }
    assert!(different_key);
    a.check_binding(&left, Route::TypedSet).unwrap();
    b.check_binding(&right, Route::TypedSet).unwrap();
    assert!(a.check_binding(&right, Route::TypedSet).is_err());
    assert!(b.check_binding(&left, Route::TypedSet).is_err());
    assert!(a.check_binding(&left, Route::TypedMap).is_err());
    assert!(matches!(
        compile_experimental_own_typed_heap_set_linked(&left, Route::LegacyMap),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn normal_linked_typed_set8_publication_rechecks_distinct_proof_route_and_never_clobbers() {
    use rable_codegen::{OwnO0PublishError, publish_experimental_own_typed_heap_set_linked};
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let proof = verify_set(REPEAT).unwrap();
    let detached = verify_set(REPEAT).unwrap();
    let a = compile_experimental_own_typed_heap_set_linked(&proof, Route::TypedSet).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out");
    for (p, route) in [
        (&detached, Route::TypedSet),
        (&proof, Route::LegacyMap),
        (&proof, Route::TypedMap),
    ] {
        assert!(matches!(
            publish_experimental_own_typed_heap_set_linked(&a, p, route, &path),
            Err(OwnO0PublishError::BindingRejected(_))
        ));
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }
    publish_experimental_own_typed_heap_set_linked(&a, &proof, Route::TypedSet, &path).unwrap();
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
            publish_experimental_own_typed_heap_set_linked(&a, &proof, Route::TypedSet, target),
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

#[test]
fn own_heap_set_profile_publication_matches_original_mode_and_sealed_bytes() {
    use rable_codegen::{OwnO0PublishError, publish_own_heap_set_profile_linked};
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let proof = verify_set(REPEAT).unwrap();
    let detached = verify_set(REPEAT).unwrap();
    let a = compile_experimental_own_typed_heap_set_linked(&proof, Route::TypedSet).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out");
    assert!(matches!(
        publish_own_heap_set_profile_linked(&a, &detached, &path),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    publish_own_heap_set_profile_linked(&a, &proof, &path).unwrap();
    let meta = fs::symlink_metadata(&path).unwrap();
    assert_eq!(meta.mode() & 0o7777, 0o500);
    assert_eq!(meta.nlink(), 1);
    assert_eq!(fs::read(&path).unwrap(), a.bytes());
    let missing = dir.path().join("missing");
    let dangling = dir.path().join("dangling");
    symlink(&missing, &dangling).unwrap();
    for target in [&path, &dangling, &missing.join("child")] {
        assert!(matches!(
            publish_own_heap_set_profile_linked(&a, &proof, target),
            Err(OwnO0PublishError::OutputRejected(_))
        ));
    }
    let now = fs::symlink_metadata(&path).unwrap();
    assert_eq!(
        (now.dev(), now.ino(), now.mode(), now.nlink()),
        (meta.dev(), meta.ino(), meta.mode(), meta.nlink())
    );
    assert_eq!(fs::read(&path).unwrap(), a.bytes());
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    assert!(!missing.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}

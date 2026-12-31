#![cfg(all(
    feature = "own-o0-file-buffer-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
//! Normal-library proof binding and source-derived abstract basename role.
//! No fixture text, host path input or generated process.
use rable_codegen::{
    OwnO0Error, OwnO0FileBufferModelPolicy, compile_experimental_own_path_valid_file_buffer_linked,
    compile_experimental_own_raw_file_buffer_linked,
    compile_experimental_own_utf8_file_buffer_linked, validate_experimental_own_file_buffer,
    validate_experimental_own_path_valid_file_buffer_runtime,
    validate_experimental_own_raw_file_buffer_runtime,
    validate_experimental_own_utf8_file_buffer_runtime,
};
use rable_logic::VerifiedFileBuffer;
use rable_semantics::{
    FileClosePolicy, FileOpenPolicy, FileReadPolicy, OpenFailure, ResourceFixtureAllocation,
    byte_buffer_cfg::implicit_file_trace::{Completion, FileSlot, Need},
    byte_vec::Value,
};

fn text(path: &[u8], capacity: u64) -> String {
    let pushes=path.iter().enumerate().map(|(i,b)| format!(
        "let added{i}: bool = vec_try_push(&mut name, {b}); let failed{i}: bool = added{i} == false; if failed{i} {{ vec_drop(name); return 5; }}"
    )).collect::<Vec<_>>().join("\n");
    r#"
#[verified]
fn main() -> u8 effects [Alloc, Io]
ensures { result == 0 || result == 1 || result == 2 || result == 3 || result == 5 || result == 6 || result == 7 }
{
    let mut name: Vec<u8> = vec_empty::<u8>();
    let enough: bool = vec_try_reserve(&mut name, PATH_CAP);
    let no_enough: bool = enough == false;
    if no_enough { vec_drop(name); return 5; }
    PATH_PUSHES
    let valid: bool = file_path_valid(&name);
    let no_valid: bool = valid == false;
    if no_valid { vec_drop(name); return 6; }
    let opened: Result<File,u8> = file_open_readonly(&name);
    match opened {
        Result::<File,u8>::Ok(f) => {
            let mut reader: File = f;
            vec_drop(name);
            let mut output: Vec<u8> = vec_empty::<u8>();
            let room: bool = vec_try_reserve(&mut output, DATA_CAP);
            let no_room: bool = room == false;
            if no_room {
                let ended: bool = file_close(reader);
                vec_drop(output);
                if ended { return 5; } else { return 7; }
            }
            let prefixed: bool = vec_try_push(&mut output, 17);
            let no_prefixed: bool = prefixed == false;
            if no_prefixed {
                let ended: bool = file_close(reader);
                vec_drop(output);
                if ended { return 5; } else { return 7; }
            }
            let mut actual: u64 = 0;
            let status: u8 = file_read_into(&mut reader, &mut output, 1, &mut actual);
            let closed: bool = file_close(reader);
            vec_drop(output);
            if closed { return status; } else { return 7; }
        },
        Result::<File,u8>::Err(code) => {
            vec_drop(name);
            return 3;
        }
    }
}
"#.replace("PATH_CAP",&path.len().to_string()).replace("PATH_PUSHES",&pushes).replace("DATA_CAP",&capacity.to_string())
}
fn raw_text(path: &[u8], capacity: u64) -> String {
    text(path, capacity).replace(
        "let valid: bool = file_path_valid(&name);\n    let no_valid: bool = valid == false;\n    if no_valid { vec_drop(name); return 6; }",
        "",
    )
}
fn proof(path: &[u8], capacity: u64) -> VerifiedFileBuffer {
    proof_source(&text(path, capacity))
}
fn proof_source(source: &str) -> VerifiedFileBuffer {
    let ast = rable_syntax::parse(source).unwrap();
    let (function, allowed) = rable_mir::byte_buffer::lower_source_file(&ast).unwrap();
    rable_logic::verify_byte_buffer_file(&function, &allowed).unwrap()
}
fn full(read: FileReadPolicy, close: FileClosePolicy) -> OwnO0FileBufferModelPolicy {
    OwnO0FileBufferModelPolicy {
        allocations: vec![ResourceFixtureAllocation::Available; 2],
        open: Some(FileOpenPolicy::Opened),
        read: Some(read),
        close: Some(close),
    }
}

#[test]
fn normal_library_source_basename_and_nonempty_destination_are_exact() {
    use FileClosePolicy::{Closed, Error as CloseError};
    use FileReadPolicy::{Data, Eof, Error as ReadError};
    for (name, reply, close, expected, prefix) in [
        (b"z9".as_slice(), Data(0), Closed, 0, vec![17, 0]),
        (b"rec".as_slice(), Data(255), Closed, 0, vec![17, 255]),
        (b"rec".as_slice(), Eof, Closed, 1, vec![17]),
        (b"z9".as_slice(), ReadError, Closed, 2, vec![17]),
        (b"z9".as_slice(), Data(255), CloseError, 7, vec![17, 255]),
    ] {
        let p = proof(name, 4);
        let policy = full(reply, close);
        let result = validate_experimental_own_file_buffer(&p, policy.clone()).unwrap();
        let h = result.source_history();
        let Completion::Returned(observation) = &h.completion else {
            panic!("expected ordinary File completion")
        };
        assert_eq!(observation.return_value, Value::U8(expected));
        assert_eq!(observation.open.as_ref().unwrap().path, name);
        assert_eq!(observation.read.as_ref().unwrap().requested, 1);
        assert_eq!(observation.read.as_ref().unwrap().prefix_after, prefix);
        assert_eq!(observation.close, Some(close == Closed));
        assert!(result.compared_events() > 0);
        assert!(result.check_binding(&p, &policy).is_ok());
        assert!(matches!(
            result.check_binding(&p.clone(), &policy),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(matches!(
            result.check_binding(&p, &OwnO0FileBufferModelPolicy::default()),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}

#[test]
fn normal_library_file_missing_and_denied_boundaries_are_not_returns() {
    use ResourceFixtureAllocation::{Available, Denied};
    let p = proof(b"q7", 4);
    for failure in [
        OpenFailure::ProbeOpen,
        OpenFailure::ProbeClose,
        OpenFailure::ReadableIdentityMismatch,
    ] {
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![Available],
            open: Some(FileOpenPolicy::Deny(failure)),
            ..Default::default()
        };
        let result = validate_experimental_own_file_buffer(&p, policy).unwrap();
        let Completion::Returned(o) = &result.source_history().completion else {
            panic!("ordinary open denial expected")
        };
        assert_eq!(o.return_value, Value::U8(3));
        assert_eq!(o.open.as_ref().unwrap().path, b"q7");
        assert!(o.read.is_none() && o.close.is_none());
    }
    let open = Some(FileOpenPolicy::Opened);
    for (policy, need, live) in [
        (
            OwnO0FileBufferModelPolicy::default(),
            Need::Allocation { requested: 2 },
            false,
        ),
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available],
                ..Default::default()
            },
            Need::Open,
            false,
        ),
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available],
                open,
                ..Default::default()
            },
            Need::Allocation { requested: 4 },
            true,
        ),
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available, Available],
                open,
                ..Default::default()
            },
            Need::Read,
            true,
        ),
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available, Available],
                open,
                read: Some(FileReadPolicy::Data(255)),
                ..Default::default()
            },
            Need::Close,
            true,
        ),
    ] {
        let result = validate_experimental_own_file_buffer(&p, policy).unwrap();
        let Completion::Missing {
            need: actual,
            state,
            ..
        } = &result.source_history().completion
        else {
            panic!("missing reply cannot fabricate return")
        };
        assert_eq!(*actual, need);
        assert_eq!(matches!(state.file, FileSlot::Live { .. }), live);
        if need == Need::Close {
            assert_eq!(state.read.as_ref().unwrap().prefix_after, [17, 255]);
            assert!(state.close.is_none());
        }
    }
    let denied = validate_experimental_own_file_buffer(
        &p,
        OwnO0FileBufferModelPolicy {
            allocations: vec![Denied],
            ..Default::default()
        },
    )
    .unwrap();
    let Completion::Returned(o) = &denied.source_history().completion else {
        panic!("ordinary allocation denial expected")
    };
    assert_eq!(o.return_value, Value::U8(5));
    assert!(o.open.is_none() && o.read.is_none() && o.close.is_none());
}

#[test]
fn normal_library_file_model_rejects_outside_bounds_and_unconsumed_replies() {
    use ResourceFixtureAllocation::{Available, Denied};
    let p = proof(b"z9", 4);
    assert!(matches!(
        validate_experimental_own_file_buffer(
            &p,
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available; 5],
                ..Default::default()
            }
        ),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        validate_experimental_own_file_buffer(
            &p,
            OwnO0FileBufferModelPolicy {
                allocations: vec![Denied],
                open: Some(FileOpenPolicy::Opened),
                ..Default::default()
            }
        ),
        Err(OwnO0Error::ModelRejected(_))
    ));
    // An early denied selected history cannot admit an entire proof with an
    // out-of-envelope alternative successful allocation or pathname.
    for p in [proof(b"z9", 65), proof(b"a/b", 4), proof(b"..", 4)] {
        assert!(matches!(
            validate_experimental_own_file_buffer(
                &p,
                OwnO0FileBufferModelPolicy {
                    allocations: vec![Denied],
                    ..Default::default()
                }
            ),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    // A strict application-path test rejects invalid UTF-8 before any open;
    // no fabricated pathname is needed in the abstract observer.
    let p = proof(&[255], 4);
    let result = validate_experimental_own_file_buffer(
        &p,
        OwnO0FileBufferModelPolicy {
            allocations: vec![Available],
            ..Default::default()
        },
    )
    .unwrap();
    let Completion::Returned(o) = &result.source_history().completion else {
        panic!("strict local rejection expected")
    };
    assert_eq!(o.return_value, Value::U8(6));
    assert!(o.open.is_none());
}

#[test]
fn normal_library_explicit_raw_file_runtime_correspondence_is_not_fallback() {
    use ResourceFixtureAllocation::Available;
    let strict = proof(b"q7", 4);
    let response = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
    assert!(matches!(
        validate_experimental_own_raw_file_buffer_runtime(&strict, response.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let old = validate_experimental_own_file_buffer(&strict, response.clone()).unwrap();
    assert!(old.raw_runtime_correspondence().is_none());

    // Distinct ordinary source and abstract basename; remove exactly the
    // strict proof operation so compilation selects original raw mode000.
    let raw_source = raw_text(b"q7", 4);
    let raw = proof_source(&raw_source);
    let actual = validate_experimental_own_raw_file_buffer_runtime(&raw, response.clone()).unwrap();
    let facts = actual.raw_runtime_correspondence().unwrap();
    assert_eq!(
        (
            facts.functions,
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text
        ),
        (11, 214, 67, 24)
    );
    assert_eq!(
        (
            facts.state_bytes,
            facts.files_bytes,
            facts.original_string_bytes,
            facts.original_unwind_references
        ),
        (520, 392, 15, 11)
    );
    assert!(matches!(facts.linked_string_bytes, 14 | 15));
    let observation_only = validate_experimental_own_file_buffer(&raw, response.clone()).unwrap();
    assert_eq!(actual.source_history(), observation_only.source_history());
    assert!(observation_only.raw_runtime_correspondence().is_none());
    assert!(actual.check_binding(&raw, &response).is_ok());
    assert!(actual.check_binding(&raw.clone(), &response).is_err());
    let Completion::Returned(o) = &actual.source_history().completion else {
        panic!("expected ordinary File completion")
    };
    assert_eq!(o.return_value, Value::U8(0));
    assert_eq!(o.read.as_ref().unwrap().prefix_after, [17, 255]);

    let pending = OwnO0FileBufferModelPolicy {
        allocations: vec![Available],
        ..Default::default()
    };
    let report = validate_experimental_own_raw_file_buffer_runtime(&raw, pending.clone()).unwrap();
    assert_eq!(report.raw_runtime_correspondence(), Some(facts));
    assert!(matches!(
        report.source_history().completion,
        Completion::Missing {
            need: Need::Open,
            ..
        }
    ));
    assert!(report.check_binding(&raw, &pending).is_ok());
}

#[test]
fn normal_library_raw_file_linked_artifact_preserves_exact_source_and_typed_pending() {
    use ResourceFixtureAllocation::Available;
    let first = proof_source(&raw_text(b"q7", 4));
    let renamed = raw_text(b"q7", 4)
        .replace("name", "name_alt")
        .replace("output", "output_alt");
    let other = proof_source(&renamed);
    let response = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
    let a = compile_experimental_own_raw_file_buffer_linked(&first, response.clone()).unwrap();
    let b = compile_experimental_own_raw_file_buffer_linked(&other, response.clone()).unwrap();
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(a.bytes(), b.bytes());
    assert_eq!(a.report().source_history(), b.report().source_history());
    assert!(a.check_binding(&first, &response).is_ok());
    assert!(a.check_binding(&first.clone(), &response).is_err());
    assert!(a.check_binding(&other, &response).is_err());
    assert!(
        a.check_binding(
            &first,
            &full(FileReadPolicy::Data(0), FileClosePolicy::Closed)
        )
        .is_err()
    );

    let report =
        validate_experimental_own_raw_file_buffer_runtime(&first, response.clone()).unwrap();
    assert_eq!(a.report().source_history(), report.source_history());
    assert_eq!(a.report().compared_events(), report.compared_events());
    assert_eq!(
        a.report().raw_runtime_correspondence(),
        report.raw_runtime_correspondence()
    );
    let facts = a.report().raw_runtime_correspondence().unwrap();
    assert_eq!(
        (
            facts.functions,
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text
        ),
        (11, 214, 67, 24)
    );
    assert_eq!(
        (
            facts.state_bytes,
            facts.files_bytes,
            facts.original_string_bytes,
            facts.original_unwind_references
        ),
        (520, 392, 15, 11)
    );
    assert!(matches!(facts.linked_string_bytes, 14 | 15));

    // Different abstract source basename, same ordinary result; actual
    // own caller embeds different source bytes, not a result-only fixture.
    let different = proof_source(&raw_text(b"r8", 4));
    let c = compile_experimental_own_raw_file_buffer_linked(&different, response.clone()).unwrap();
    assert_ne!(a.bytes(), c.bytes());
    for art in [&a, &c] {
        let Completion::Returned(observation) = &art.report().source_history().completion else {
            panic!("expected ordinary File completion")
        };
        assert_eq!(observation.return_value, Value::U8(0));
        assert_eq!(observation.read.as_ref().unwrap().prefix_after, [17, 255]);
    }

    // Same exact proof/caller, distinct policy. Typed missing-open evidence
    // remains a retained source prefix, not an ordinary returned result.
    let pending = OwnO0FileBufferModelPolicy {
        allocations: vec![Available],
        ..Default::default()
    };
    let incomplete =
        compile_experimental_own_raw_file_buffer_linked(&first, pending.clone()).unwrap();
    assert_eq!(a.bytes(), incomplete.bytes());
    assert_eq!(
        a.report().raw_runtime_correspondence(),
        incomplete.report().raw_runtime_correspondence()
    );
    assert!(matches!(
        incomplete.report().source_history().completion,
        Completion::Missing {
            need: Need::Open,
            ..
        }
    ));
    assert!(incomplete.check_binding(&first, &pending).is_ok());
    assert!(incomplete.check_binding(&first, &response).is_err());

    let strict = proof(b"q7", 4);
    assert!(matches!(
        compile_experimental_own_raw_file_buffer_linked(&strict, response.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(
        validate_experimental_own_file_buffer(&strict, response)
            .unwrap()
            .raw_runtime_correspondence()
            .is_none()
    );
}

#[test]
fn normal_library_path_valid_runtime_report_is_exact_and_never_raw_fallback() {
    use ResourceFixtureAllocation::Available;
    let strict = proof(b"q7", 4);
    let response = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
    let report =
        validate_experimental_own_path_valid_file_buffer_runtime(&strict, response.clone())
            .unwrap();
    let facts = report.path_valid_runtime_correspondence().unwrap();
    assert!(report.raw_runtime_correspondence().is_none());
    assert_eq!(
        (
            facts.functions,
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text
        ),
        (12, 230, 67, 29)
    );
    assert_eq!(
        (
            facts.state_bytes,
            facts.files_bytes,
            facts.original_string_bytes,
            facts.original_unwind_references
        ),
        (520, 392, 15, 12)
    );
    assert_eq!((facts.table_bytes, facts.linked_rodata_bytes), (63, 79));
    assert!(matches!(facts.linked_string_bytes, 14 | 15));
    assert_eq!(
        facts.alignment_padding_bytes + facts.linked_string_bytes,
        16
    );
    let ordinary = validate_experimental_own_file_buffer(&strict, response.clone()).unwrap();
    assert_eq!(ordinary.source_history(), report.source_history());
    assert!(ordinary.raw_runtime_correspondence().is_none());
    assert!(ordinary.path_valid_runtime_correspondence().is_none());
    assert!(report.check_binding(&strict, &response).is_ok());
    assert!(report.check_binding(&strict.clone(), &response).is_err());
    let Completion::Returned(observation) = &report.source_history().completion else {
        panic!("expected ordinary File completion")
    };
    assert_eq!(observation.return_value, Value::U8(0));
    assert_eq!(observation.read.as_ref().unwrap().prefix_after, [17, 255]);

    let pending = OwnO0FileBufferModelPolicy {
        allocations: vec![Available],
        ..Default::default()
    };
    let incomplete =
        validate_experimental_own_path_valid_file_buffer_runtime(&strict, pending.clone()).unwrap();
    assert_eq!(incomplete.path_valid_runtime_correspondence(), Some(facts));
    assert!(matches!(
        incomplete.source_history().completion,
        Completion::Missing {
            need: Need::Open,
            ..
        }
    ));
    assert!(incomplete.check_binding(&strict, &pending).is_ok());

    // Invalid UTF-8 bytes are an abstract source literal in the already
    // supported local path-valid test; no open is invented.
    let rejected = proof(&[255], 4);
    let invalid =
        validate_experimental_own_path_valid_file_buffer_runtime(&rejected, pending).unwrap();
    assert_eq!(invalid.path_valid_runtime_correspondence(), Some(facts));
    let Completion::Returned(observation) = &invalid.source_history().completion else {
        panic!("expected local path-validation rejection")
    };
    assert_eq!(observation.return_value, Value::U8(6));
    assert!(observation.open.is_none());

    let raw = proof_source(&raw_text(b"q7", 4));
    assert!(matches!(
        validate_experimental_own_path_valid_file_buffer_runtime(&raw, response.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        validate_experimental_own_raw_file_buffer_runtime(&strict, response.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_raw_file_buffer_linked(&strict, response),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn normal_library_path_valid_file_linked_artifact_preserves_exact_source_and_typed_pending() {
    use ResourceFixtureAllocation::Available;
    let first = proof(b"q7", 4);
    let second = proof(b"r8", 4);
    let response = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
    let a =
        compile_experimental_own_path_valid_file_buffer_linked(&first, response.clone()).unwrap();
    let b =
        compile_experimental_own_path_valid_file_buffer_linked(&second, response.clone()).unwrap();
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(&b.bytes()[..4], b"\x7fELF");
    assert_ne!(a.bytes(), b.bytes());
    a.check_binding(&first, &response).unwrap();
    b.check_binding(&second, &response).unwrap();
    assert!(a.check_binding(&first.clone(), &response).is_err());
    assert!(a.check_binding(&second, &response).is_err());
    assert!(
        a.check_binding(
            &first,
            &full(FileReadPolicy::Data(0), FileClosePolicy::Closed)
        )
        .is_err()
    );

    let ordinary =
        validate_experimental_own_path_valid_file_buffer_runtime(&first, response.clone()).unwrap();
    assert_eq!(a.report().source_history(), ordinary.source_history());
    assert_eq!(a.report().compared_events(), ordinary.compared_events());
    assert_eq!(
        a.report().path_valid_runtime_correspondence(),
        ordinary.path_valid_runtime_correspondence()
    );
    let facts = a.report().path_valid_runtime_correspondence().unwrap();
    assert_eq!(
        (
            facts.functions,
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text
        ),
        (12, 230, 67, 29)
    );
    assert_eq!(
        (
            facts.state_bytes,
            facts.files_bytes,
            facts.table_bytes,
            facts.linked_rodata_bytes
        ),
        (520, 392, 63, 79)
    );
    assert_eq!(
        facts.alignment_padding_bytes + facts.linked_string_bytes,
        16
    );
    for (art, basename) in [(&a, b"q7".as_slice()), (&b, b"r8".as_slice())] {
        assert!(art.report().raw_runtime_correspondence().is_none());
        assert!(art.report().utf8_runtime_correspondence().is_none());
        assert_eq!(
            art.report().path_valid_runtime_correspondence(),
            Some(facts)
        );
        let Completion::Returned(observation) = &art.report().source_history().completion else {
            panic!("expected ordinary File completion");
        };
        assert_eq!(observation.return_value, Value::U8(0));
        assert_eq!(observation.open.as_ref().unwrap().path, basename);
        assert_eq!(observation.read.as_ref().unwrap().prefix_after, [17, 255]);
    }

    // Same exact proof/caller, different abstract policy. Missing open
    // remains its original typed prefix instead of fabricating a return.
    let pending = OwnO0FileBufferModelPolicy {
        allocations: vec![Available],
        ..Default::default()
    };
    let incomplete =
        compile_experimental_own_path_valid_file_buffer_linked(&first, pending.clone()).unwrap();
    assert_eq!(a.bytes(), incomplete.bytes());
    assert_eq!(
        incomplete.report().path_valid_runtime_correspondence(),
        Some(facts)
    );
    assert!(matches!(
        incomplete.report().source_history().completion,
        Completion::Missing {
            need: Need::Open,
            ..
        }
    ));
    incomplete.check_binding(&first, &pending).unwrap();
    assert!(incomplete.check_binding(&first, &response).is_err());

    // Invalid source literal is rejected locally, no abstract open response
    // or pathname is introduced by this artifact API.
    let invalid_proof = proof(&[255], 4);
    let invalid =
        compile_experimental_own_path_valid_file_buffer_linked(&invalid_proof, pending.clone())
            .unwrap();
    assert_eq!(
        invalid.report().path_valid_runtime_correspondence(),
        Some(facts)
    );
    let Completion::Returned(observation) = &invalid.report().source_history().completion else {
        panic!("expected local path-validation rejection");
    };
    assert_eq!(observation.return_value, Value::U8(6));
    assert!(observation.open.is_none());
    invalid.check_binding(&invalid_proof, &pending).unwrap();

    let raw = proof_source(&raw_text(b"q7", 4));
    assert!(matches!(
        compile_experimental_own_path_valid_file_buffer_linked(&raw, response.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_raw_file_buffer_linked(&first, response.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    // Valid source graphs in distinct standalone UTF-8 configurations
    // remain rejected, both with and without a separate path-valid call.
    for source in [raw_text(b"q7", 4), text(b"q7", 4)] {
        let other = source.replace("let opened: Result<File,u8>", "let utf8: bool = vec_utf8_valid(&name); let not_utf8: bool = utf8 == false; if not_utf8 { vec_drop(name); return 6; } let opened: Result<File,u8>");
        let other = proof_source(&other);
        assert!(matches!(
            compile_experimental_own_path_valid_file_buffer_linked(&other, response.clone()),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(matches!(
            compile_experimental_own_raw_file_buffer_linked(&other, response.clone()),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

fn standalone_utf8_text(path: &[u8], capacity: u64) -> String {
    raw_text(path, capacity)
        .replace("result == 7 }", "result == 7 || result == 8 }")
        .replace(
            "vec_drop(output);\n            if closed { return status; } else { return 7; }",
            "let valid: bool = vec_utf8_valid(&output);\n            let data: bool = status == 0;\n            vec_drop(output);\n            if closed { if data { if valid { return 0; } else { return 8; } } return status; } else { return 7; }",
        )
}

#[test]
fn normal_library_standalone_utf8_file_exact_owner_and_finite_histories() {
    use FileClosePolicy::{Closed, Error as CloseError};
    use FileReadPolicy::{Data, Eof, Error as ReadError};
    use rable_mir::ownership::{byte_buffer::Op, cfg::Location};
    let p = proof_source(&standalone_utf8_text(b"utf", 4));
    for (reply, close, expected, bytes, valid) in [
        (Data(0), Closed, 0, vec![17, 0], true),
        (Data(127), Closed, 0, vec![17, 127], true),
        (Data(128), Closed, 8, vec![17, 128], false),
        (Data(255), Closed, 8, vec![17, 255], false),
        (Eof, Closed, 1, vec![17], true),
        (ReadError, Closed, 2, vec![17], true),
        (Data(255), CloseError, 7, vec![17, 255], false),
    ] {
        let policy = full(reply, close);
        let report =
            validate_experimental_own_utf8_file_buffer_runtime(&p, policy.clone()).unwrap();
        let facts = report.utf8_runtime_correspondence().unwrap();
        assert_eq!(
            (
                facts.functions,
                facts.relative_text,
                facts.absolute_text,
                facts.signed_absolute_text
            ),
            (12, 230, 67, 29)
        );
        assert_eq!(
            (
                facts.state_bytes,
                facts.files_bytes,
                facts.original_string_bytes,
                facts.original_unwind_references
            ),
            (520, 392, 15, 12)
        );
        assert_eq!((facts.table_bytes, facts.linked_rodata_bytes), (63, 79));
        assert!(matches!(facts.linked_string_bytes, 14 | 15));
        assert_eq!(
            facts.alignment_padding_bytes + facts.linked_string_bytes,
            16
        );
        assert!(report.raw_runtime_correspondence().is_none());
        assert!(report.path_valid_runtime_correspondence().is_none());
        assert!(report.check_binding(&p, &policy).is_ok());
        let h = report.source_history();
        let Completion::Returned(observation) = &h.completion else {
            panic!("expected File UTF-8 return")
        };
        assert_eq!(observation.return_value, Value::U8(expected));
        assert_eq!(observation.open.as_ref().unwrap().path, b"utf");
        assert_eq!(observation.read.as_ref().unwrap().prefix_after, bytes);
        assert_eq!(observation.close, Some(close == Closed));
        let mut utf8_events = 0;
        for event in &h.events {
            let Location::Event { block, index } = event.location else {
                continue;
            };
            let Op::Utf8Valid { owner, dest } = p.function().blocks[block].ops[index] else {
                continue;
            };
            let before = event
                .before
                .bytes
                .live_owners
                .iter()
                .find(|o| o.local == owner)
                .unwrap();
            let after = event
                .after
                .bytes
                .live_owners
                .iter()
                .find(|o| o.local == owner)
                .unwrap();
            assert_eq!(before, after);
            assert_eq!(before.initial, bytes);
            assert_eq!(event.after.bytes.scalars[dest], Some(Value::Bool(valid)));
            assert!(matches!(
                event.effect,
                rable_semantics::byte_buffer_cfg::implicit_file_trace::Effect::None
            ));
            utf8_events += 1;
        }
        assert_eq!(utf8_events, 1);
    }
}

#[test]
fn normal_library_standalone_utf8_file_valid_multibyte_and_truncated_prefix() {
    // Independently valid two-byte prefix versus incomplete sequence from
    // the same source, not a byte-only ASCII assumption.
    let source = standalone_utf8_text(b"ut", 4).replace(
        "vec_try_push(&mut output, 17)",
        "vec_try_push(&mut output, 194)",
    );
    let p = proof_source(&source);
    for (reply, expected, bytes) in [
        (FileReadPolicy::Data(128), 0, vec![194, 128]),
        (FileReadPolicy::Data(65), 8, vec![194, 65]),
        (FileReadPolicy::Eof, 1, vec![194]),
    ] {
        let report = validate_experimental_own_utf8_file_buffer_runtime(
            &p,
            full(reply, FileClosePolicy::Closed),
        )
        .unwrap();
        assert!(report.utf8_runtime_correspondence().is_some());
        let Completion::Returned(observation) = &report.source_history().completion else {
            panic!("expected File UTF-8 return")
        };
        assert_eq!(observation.return_value, Value::U8(expected));
        assert_eq!(observation.read.as_ref().unwrap().prefix_after, bytes);
    }
    // Three-byte sequences enter the separate compiler-owned table branch.
    for (middle, expected) in [(160, 0), (159, 8)] {
        let source = standalone_utf8_text(b"ut", 4).replace(
            "let prefixed: bool = vec_try_push(&mut output, 17);",
            &format!("let first: bool = vec_try_push(&mut output, 224); let prefixed: bool = vec_try_push(&mut output, {middle});"),
        );
        let p = proof_source(&source);
        let report = validate_experimental_own_utf8_file_buffer_runtime(
            &p,
            full(FileReadPolicy::Data(128), FileClosePolicy::Closed),
        )
        .unwrap();
        let Completion::Returned(observation) = &report.source_history().completion else {
            panic!("expected File UTF-8 return")
        };
        assert_eq!(observation.return_value, Value::U8(expected));
        assert_eq!(
            observation.read.as_ref().unwrap().prefix_after,
            [224, middle, 128]
        );
    }
}

#[test]
fn normal_library_standalone_utf8_file_typed_pending_refusal_and_mode_separation() {
    use ResourceFixtureAllocation::{Available, Denied};
    let source = standalone_utf8_text(b"utf", 4);
    let p = proof_source(&source);
    for (policy, expected) in [
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Denied],
                ..Default::default()
            },
            Some(5),
        ),
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available, Denied],
                open: Some(FileOpenPolicy::Opened),
                close: Some(FileClosePolicy::Closed),
                ..Default::default()
            },
            Some(5),
        ),
        (
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available, Available],
                open: Some(FileOpenPolicy::Opened),
                ..Default::default()
            },
            None,
        ),
    ] {
        let report =
            validate_experimental_own_utf8_file_buffer_runtime(&p, policy.clone()).unwrap();
        assert!(report.utf8_runtime_correspondence().is_some());
        match (&report.source_history().completion, expected) {
            (Completion::Returned(o), Some(status)) => {
                assert_eq!(o.return_value, Value::U8(status));
                assert!(o.read.is_none());
            }
            (
                Completion::Missing {
                    need: Need::Read,
                    state,
                    ..
                },
                None,
            ) => {
                assert!(matches!(state.file, FileSlot::Live { .. }));
                assert!(state.read.is_none() && state.close.is_none());
                assert!(state.bytes.live_owners.iter().any(|o| o.initial == [17]));
            }
            _ => panic!("typed missing read/refusal differs"),
        }
        assert!(report.check_binding(&p, &policy).is_ok());
    }
    let reply = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
    let report = validate_experimental_own_file_buffer(&p, reply.clone()).unwrap();
    assert!(report.utf8_runtime_correspondence().is_none());
    assert!(report.raw_runtime_correspondence().is_none());
    assert!(report.path_valid_runtime_correspondence().is_none());
    assert!(matches!(
        validate_experimental_own_raw_file_buffer_runtime(&p, reply.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        validate_experimental_own_path_valid_file_buffer_runtime(&p, reply.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_path_valid_file_buffer_linked(&p, reply.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_raw_file_buffer_linked(&p, reply),
        Err(OwnO0Error::RouteRejected(_))
    ));
    // Mixed path-valid and repeated UTF-8 graphs reject even when the
    // selected policy would never reach either operation.
    let strict_utf8 = source.replace("let opened: Result<File,u8>", "let valid_path: bool = file_path_valid(&name); let no_valid: bool = valid_path == false; if no_valid { vec_drop(name); return 6; } let opened: Result<File,u8>");
    let mixed = proof_source(&strict_utf8);
    let early_deny = OwnO0FileBufferModelPolicy {
        allocations: vec![Denied],
        ..Default::default()
    };
    assert!(matches!(
        compile_experimental_own_raw_file_buffer_linked(&mixed, early_deny.clone()),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_path_valid_file_buffer_linked(&mixed, early_deny),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let repeated_utf8 = source.replace(
        "let valid: bool = vec_utf8_valid(&output);",
        "let other: bool = vec_utf8_valid(&output); let valid: bool = vec_utf8_valid(&output);",
    );
    for source in [
        raw_text(b"utf", 4),
        text(b"utf", 4),
        strict_utf8,
        repeated_utf8,
    ] {
        let other = proof_source(&source);
        assert!(matches!(
            compile_experimental_own_utf8_file_buffer_linked(
                &other,
                OwnO0FileBufferModelPolicy {
                    allocations: vec![Denied],
                    ..Default::default()
                }
            ),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(matches!(
            validate_experimental_own_utf8_file_buffer_runtime(
                &other,
                OwnO0FileBufferModelPolicy {
                    allocations: vec![Denied],
                    ..Default::default()
                }
            ),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

#[test]
fn normal_library_standalone_utf8_file_linked_artifact_preserves_exact_source_and_typed_pending() {
    use ResourceFixtureAllocation::{Available, Denied};
    let first = proof_source(&standalone_utf8_text(b"u7", 4));
    let second = proof_source(&standalone_utf8_text(b"v8", 4));
    let invalid_policy = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
    let valid_policy = full(FileReadPolicy::Data(127), FileClosePolicy::Closed);
    let a =
        compile_experimental_own_utf8_file_buffer_linked(&first, invalid_policy.clone()).unwrap();
    let b =
        compile_experimental_own_utf8_file_buffer_linked(&second, invalid_policy.clone()).unwrap();
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(&b.bytes()[..4], b"\x7fELF");
    assert_ne!(a.bytes(), b.bytes());
    a.check_binding(&first, &invalid_policy).unwrap();
    b.check_binding(&second, &invalid_policy).unwrap();
    assert!(a.check_binding(&first.clone(), &invalid_policy).is_err());
    assert!(a.check_binding(&second, &invalid_policy).is_err());
    assert!(a.check_binding(&first, &valid_policy).is_err());
    let report =
        validate_experimental_own_utf8_file_buffer_runtime(&first, invalid_policy.clone()).unwrap();
    assert_eq!(a.report().source_history(), report.source_history());
    assert_eq!(a.report().compared_events(), report.compared_events());
    let facts = report.utf8_runtime_correspondence().unwrap();
    assert_eq!(a.report().utf8_runtime_correspondence(), Some(facts));
    assert_eq!(
        (
            facts.functions,
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text
        ),
        (12, 230, 67, 29)
    );
    assert_eq!(
        (
            facts.state_bytes,
            facts.files_bytes,
            facts.table_bytes,
            facts.linked_rodata_bytes
        ),
        (520, 392, 63, 79)
    );
    for (art, basename) in [(&a, b"u7".as_slice()), (&b, b"v8".as_slice())] {
        assert!(art.report().raw_runtime_correspondence().is_none());
        assert!(art.report().path_valid_runtime_correspondence().is_none());
        assert_eq!(art.report().utf8_runtime_correspondence(), Some(facts));
        let Completion::Returned(observation) = &art.report().source_history().completion else {
            panic!("expected File UTF-8 return")
        };
        assert_eq!(observation.return_value, Value::U8(8));
        assert_eq!(observation.open.as_ref().unwrap().path, basename);
        assert_eq!(observation.read.as_ref().unwrap().prefix_after, [17, 255]);
    }
    let valid =
        compile_experimental_own_utf8_file_buffer_linked(&first, valid_policy.clone()).unwrap();
    assert_eq!(a.bytes(), valid.bytes());
    valid.check_binding(&first, &valid_policy).unwrap();
    let Completion::Returned(observation) = &valid.report().source_history().completion else {
        panic!("expected File UTF-8 return")
    };
    assert_eq!(observation.return_value, Value::U8(0));
    assert_eq!(observation.read.as_ref().unwrap().prefix_after, [17, 127]);
    let pending = OwnO0FileBufferModelPolicy {
        allocations: vec![Available, Available],
        open: Some(FileOpenPolicy::Opened),
        ..Default::default()
    };
    let incomplete =
        compile_experimental_own_utf8_file_buffer_linked(&first, pending.clone()).unwrap();
    assert_eq!(a.bytes(), incomplete.bytes());
    assert_eq!(
        incomplete.report().utf8_runtime_correspondence(),
        Some(facts)
    );
    let Completion::Missing {
        need: Need::Read,
        state,
        ..
    } = &incomplete.report().source_history().completion
    else {
        panic!("typed missing read remains incomplete")
    };
    assert!(matches!(state.file, FileSlot::Live { .. }));
    assert!(state.read.is_none() && state.close.is_none());
    assert!(state.bytes.live_owners.iter().any(|o| o.initial == [17]));
    incomplete.check_binding(&first, &pending).unwrap();
    assert!(incomplete.check_binding(&first, &invalid_policy).is_err());
    let refusal = OwnO0FileBufferModelPolicy {
        allocations: vec![Denied],
        ..Default::default()
    };
    let refused =
        compile_experimental_own_utf8_file_buffer_linked(&first, refusal.clone()).unwrap();
    assert_eq!(refused.bytes(), a.bytes());
    let Completion::Returned(observation) = &refused.report().source_history().completion else {
        panic!("expected allocation refusal")
    };
    assert_eq!(observation.return_value, Value::U8(5));
    assert!(observation.read.is_none() && observation.close.is_none());
    refused.check_binding(&first, &refusal).unwrap();
}

#[cfg(feature = "own-o0-original-file-nonexec-publication")]
mod selected_data {
    use super::*;
    use rable_codegen::OwnO0ByteOutputDirectory;
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt, symlink},
        path::Path,
    };

    fn private() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        dir
    }
    fn identity(path: &Path) -> (u64, u64, u64, u32, u64) {
        let m = fs::symlink_metadata(path).unwrap();
        (m.dev(), m.ino(), m.len(), m.mode(), m.nlink())
    }
    fn selected_policies() -> [OwnO0FileBufferModelPolicy; 3] {
        use ResourceFixtureAllocation::{Available, Denied};
        [
            full(FileReadPolicy::Data(255), FileClosePolicy::Closed),
            OwnO0FileBufferModelPolicy {
                allocations: vec![Available, Available],
                open: Some(FileOpenPolicy::Opened),
                ..Default::default()
            },
            OwnO0FileBufferModelPolicy {
                allocations: vec![Denied],
                ..Default::default()
            },
        ]
    }
    #[test]
    fn original_file_selected_data_three_modes_full_missing_denied_no_launch() {
        let dir = private();
        let root = OwnO0ByteOutputDirectory::open_private(dir.path()).unwrap();
        // These are actual original source basenames. They are model
        // roles, never host path inputs. The fixture file must be untouched.
        fs::write(dir.path().join("q7"), b"not model data").unwrap();
        let input_id = identity(&dir.path().join("q7"));
        macro_rules! selected_mode {
            ($mode:literal, $source:expr, $compile:ident) => {{
                let p = proof_source(&$source);
                let mut expected = None;
                for (i, policy) in selected_policies().into_iter().enumerate() {
                    let artifact = $compile(&p, policy.clone()).unwrap();
                    let output = format!("{}-{i}", $mode);
                    artifact.publish_selected_policy_data(&p, &policy, &root, &output).unwrap();
                    let path = dir.path().join(&output);
                    let bytes = fs::read(&path).unwrap();
                    assert_eq!(bytes, artifact.bytes());
                    let original = identity(&path);
                    assert_eq!((original.2, original.3 & 0o7777, original.4), (bytes.len() as u64, 0o600, 1));
                    if let Some(expected) = &expected {
                        assert_eq!(expected, &bytes);
                    } else { expected = Some(bytes.clone()); }
                    if i == 1 {
                        assert!(matches!(artifact.report().source_history().completion, Completion::Missing { need: Need::Read, .. }));
                    } else {
                        assert!(matches!(artifact.report().source_history().completion, Completion::Returned(_)));
                    }
                    assert!(artifact.publish_selected_policy_data(&p, &policy, &root, &output).is_err());
                    assert!(artifact.publish_selected_policy_data(&p.clone(), &policy, &root, "detached").is_err());
                    let changed = selected_policies()[(i+1)%3].clone();
                    assert!(artifact.publish_selected_policy_data(&p, &changed, &root, "wrong-policy").is_err());
                    assert_eq!(identity(&path), original);
                    assert_eq!(fs::read(path).unwrap(), bytes);
                    assert_eq!(identity(&dir.path().join("q7")), input_id);
                    assert_eq!(fs::read(dir.path().join("q7")).unwrap(), b"not model data");
                    println!("original selected FileBuffer {} policy {i}: {} exact data bytes, mode0600, no generated host", $mode, bytes.len());
                }
            }};
        }
        selected_mode!(
            "raw000",
            raw_text(b"q7", 4),
            compile_experimental_own_raw_file_buffer_linked
        );
        selected_mode!(
            "path001",
            text(b"q7", 4),
            compile_experimental_own_path_valid_file_buffer_linked
        );
        selected_mode!(
            "utf8100",
            standalone_utf8_text(b"q7", 4),
            compile_experimental_own_utf8_file_buffer_linked
        );
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 10);
    }

    #[test]
    fn original_file_selected_data_refuses_existing_alias_unsafe_parent_no_launch() {
        let p = proof_source(&raw_text(b"q7", 4));
        let detached = proof_source(&raw_text(b"v8", 4));
        let policy = full(FileReadPolicy::Data(255), FileClosePolicy::Closed);
        let artifact = compile_experimental_own_raw_file_buffer_linked(&p, policy.clone()).unwrap();
        let dir = private();
        let root = OwnO0ByteOutputDirectory::open_private(dir.path()).unwrap();
        let input = dir.path().join("q7");
        fs::write(&input, b"not model data").unwrap();
        assert!(
            artifact
                .publish_selected_policy_data(&detached, &policy, &root, "out")
                .is_err()
        );
        let alias = dir.path().join("alias");
        let dangling = dir.path().join("dangling");
        let hard = dir.path().join("input-alias");
        let directory = dir.path().join("directory");
        let occupied = dir.path().join("occupied");
        symlink("q7", &alias).unwrap();
        symlink("missing", &dangling).unwrap();
        fs::hard_link(&input, &hard).unwrap();
        fs::create_dir(&directory).unwrap();
        fs::set_permissions(&directory, fs::Permissions::from_mode(0o755)).unwrap();
        fs::write(&occupied, b"occupant").unwrap();
        let before = identity(&input);
        let entries = fs::read_dir(dir.path()).unwrap().count();
        assert!(OwnO0ByteOutputDirectory::open_private(&directory).is_err());
        for leaf in [
            "q7",
            "alias",
            "dangling",
            "input-alias",
            "directory",
            "occupied",
        ] {
            let path = dir.path().join(leaf);
            let held = identity(&path);
            assert!(
                artifact
                    .publish_selected_policy_data(&p, &policy, &root, leaf)
                    .is_err()
            );
            assert_eq!(identity(&path), held);
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), entries);
        }
        for leaf in ["", "/", "../out", ".", "..", "sub/file", "file/"] {
            assert!(
                artifact
                    .publish_selected_policy_data(&p, &policy, &root, leaf)
                    .is_err()
            );
        }
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755)).unwrap();
        assert!(
            artifact
                .publish_selected_policy_data(&p, &policy, &root, "out")
                .is_err()
        );
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(identity(&input), before);
        assert_eq!(fs::read(&input).unwrap(), b"not model data");
        assert_eq!(fs::read(&occupied).unwrap(), b"occupant");
        assert_eq!(fs::read_link(&alias).unwrap(), Path::new("q7"));
        assert_eq!(fs::read_link(&dangling).unwrap(), Path::new("missing"));
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), entries);
        let wrong_mode = proof_source(&standalone_utf8_text(b"q7", 4));
        assert!(matches!(
            compile_experimental_own_raw_file_buffer_linked(&wrong_mode, policy.clone()),
            Err(OwnO0Error::RouteRejected(_))
        ));
        let too_large = proof_source(&raw_text(b"q7", 65));
        assert!(matches!(
            compile_experimental_own_raw_file_buffer_linked(&too_large, policy),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

#[cfg(feature = "own-o0-original-file-build-admission")]
mod all_policy_admission {
    use super::*;
    use rable_codegen::{OwnO0OriginalFileMode, capture_own_original_file_admission_data};

    #[test]
    fn original_file_three_modes_all_policies_same_held_data_no_launch() {
        for (text, mode) in [
            (raw_text(b"r1", 4), OwnO0OriginalFileMode::Raw),
            (text(b"p1", 4), OwnO0OriginalFileMode::PathValid),
            (
                standalone_utf8_text(b"u1", 4),
                OwnO0OriginalFileMode::StandaloneUtf8,
            ),
        ] {
            let proof = proof_source(&text);
            let held = capture_own_original_file_admission_data(&proof).unwrap();
            let report = held.replay(&proof).unwrap();
            assert_eq!(report.mode, mode);
            assert_eq!(report.complete_source_histories, proof.normal_paths());
            assert!(report.missing_source_histories > 0);
            assert!(report.denied_stage_rows > 1);
            assert!(
                report.decoded_histories
                    > report.complete_source_histories + report.missing_source_histories
            );
            assert_eq!(
                report.deterministic_threshold_rows,
                2 * (OpenFailure::ALL.len() + 516)
            );
            assert!(held.replay(&proof.clone()).is_err());
            eprintln!("original File {report:?}");
        }
    }

    #[test]
    fn original_file_admission_refuses_outside_existing_limits_and_mode_no_launch() {
        for source in [
            raw_text(b"x", 65),
            raw_text(b"../x", 4),
            standalone_utf8_text(b"x", 4).replace(
                "let opened: Result<File,u8>",
                "let valid_path: bool = file_path_valid(&name); let not_valid: bool = valid_path == false; if not_valid { vec_drop(name); return 6; } let opened: Result<File,u8>",
            ),
        ] {
            let proof = proof_source(&source);
            assert!(matches!(capture_own_original_file_admission_data(&proof), Err(OwnO0Error::RouteRejected(_))));
        }
    }
}

#[cfg(feature = "own-o0-original-file-build")]
mod restricted_all_policy_build {
    use super::*;
    use rable_codegen::{OwnO0ByteOutputDirectory, prepare_own_original_file_build};
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
    };

    #[test]
    fn original_file_restricted_build_three_modes_exact_output_no_launch() {
        let tmp = tempfile::tempdir().unwrap();
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let root = OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
        fs::write(tmp.path().join("input"), b"fixture-unmodified").unwrap();
        for (src, mode, leaf) in [
            (raw_text(b"input", 4), 0, "raw"),
            (text(b"input", 4), 1, "path"),
            (standalone_utf8_text(b"input", 4), 2, "utf8"),
        ] {
            let proof = proof_source(&src);
            let build = prepare_own_original_file_build(&proof).unwrap();
            build.publish(&proof, &root, leaf).unwrap();
            let exe = tmp.path().join(leaf);
            let bytes = fs::read(&exe).unwrap();
            assert_eq!(
                fs::metadata(&exe).unwrap().permissions().mode() & 0o7777,
                0o500
            );
            assert!(bytes.starts_with(b"\x7fELF"));
            let policy = full(FileReadPolicy::Data(42), FileClosePolicy::Closed);
            let data_leaf = format!("{leaf}-data");
            let expected = match mode {
                0 => {
                    let a = compile_experimental_own_raw_file_buffer_linked(&proof, policy.clone())
                        .unwrap();
                    a.publish_selected_policy_data(&proof, &policy, &root, &data_leaf)
                        .unwrap();
                    a.bytes().to_vec()
                }
                1 => {
                    let a = compile_experimental_own_path_valid_file_buffer_linked(
                        &proof,
                        policy.clone(),
                    )
                    .unwrap();
                    a.publish_selected_policy_data(&proof, &policy, &root, &data_leaf)
                        .unwrap();
                    a.bytes().to_vec()
                }
                _ => {
                    let a =
                        compile_experimental_own_utf8_file_buffer_linked(&proof, policy.clone())
                            .unwrap();
                    a.publish_selected_policy_data(&proof, &policy, &root, &data_leaf)
                        .unwrap();
                    a.bytes().to_vec()
                }
            };
            assert_eq!(bytes, expected);
            assert_eq!(fs::read(tmp.path().join(&data_leaf)).unwrap(), expected);
            assert_eq!(
                fs::metadata(tmp.path().join(data_leaf))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o7777,
                0o600
            );
            assert_eq!(
                fs::read(tmp.path().join("input")).unwrap(),
                b"fixture-unmodified"
            );
            eprintln!(
                "restricted original File Build {leaf}: {} exact bytes, fixed0500 versus data0600",
                bytes.len()
            );
        }
    }

    #[test]
    fn original_file_restricted_build_refuses_existing_path_and_outside_limits_no_launch() {
        let proof = proof_source(&raw_text(b"input", 4));
        let build = prepare_own_original_file_build(&proof).unwrap();
        let tmp = tempfile::tempdir().unwrap();
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let root = OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
        let input = tmp.path().join("input");
        fs::write(&input, b"immutable input").unwrap();
        fs::hard_link(&input, tmp.path().join("alias")).unwrap();
        symlink(&input, tmp.path().join("symlink")).unwrap();
        fs::create_dir(tmp.path().join("directory")).unwrap();
        for leaf in [
            "input",
            "alias",
            "symlink",
            "directory",
            "../out",
            ".",
            "x/",
            "bad\0leaf",
        ] {
            assert!(build.publish(&proof, &root, leaf).is_err());
        }
        assert!(build.publish(&proof.clone(), &root, "out").is_err());
        assert_eq!(fs::read(&input).unwrap(), b"immutable input");
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 4);
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o755)).unwrap();
        assert!(build.publish(&proof, &root, "out").is_err());
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        for source in [
            raw_text(b"x", 65), raw_text(b"../x", 4),
            standalone_utf8_text(b"x", 4).replace(
                "let opened: Result<File,u8>",
                "let valid_path: bool = file_path_valid(&name); let not_valid: bool = valid_path == false; if not_valid { vec_drop(name); return 6; } let opened: Result<File,u8>",
            ),
        ] {
            let bad = proof_source(&source);
            assert!(matches!(prepare_own_original_file_build(&bad), Err(OwnO0Error::RouteRejected(_))));
        }
    }
}

#[cfg(feature = "own-o0-original-file-combined-model")]
mod combined_model {
    use super::*;
    use rable_codegen::capture_own_original_combined_file_model;
    fn combined_text(path: &[u8], capacity: u64) -> String {
        standalone_utf8_text(path, capacity).replace(
            "let opened: Result<File,u8>",
            "let valid_path: bool = file_path_valid(&name); let not_valid: bool = valid_path == false; if not_valid { vec_drop(name); return 6; } let opened: Result<File,u8>",
        )
    }

    #[test]
    fn original_combined_file_model_normal_scope_and_replay_no_launch() {
        for name in [b"j1".as_slice(), b"k2".as_slice()] {
            let p = proof_source(&combined_text(name, 4));
            let a = capture_own_original_combined_file_model(&p).unwrap();
            let report = a.replay(&p).unwrap();
            assert_eq!(report.complete_source_histories, p.normal_paths());
            assert!(report.missing_source_histories > 0);
            assert!(report.denied_stage_rows > 1);
            assert_eq!(
                report.deterministic_threshold_rows,
                2 * (OpenFailure::ALL.len() + 516)
            );
            assert!(a.replay(&p.clone()).is_err());
            let different = proof_source(&combined_text(b"x3", 4));
            assert!(a.replay(&different).is_err());
            assert!(rable_codegen::capture_own_original_file_admission_data(&p).is_err());
            #[cfg(feature = "own-o0-original-file-build")]
            assert!(rable_codegen::prepare_own_original_file_build(&p).is_err());
            eprintln!("original combined File model-data {report:?}");
        }
    }

    #[cfg(feature = "own-o0-original-file-combined-build")]
    #[test]
    fn original_combined_file_build_normal_exact_private_outputs_no_launch() {
        use rable_codegen::{OwnO0ByteOutputDirectory, prepare_own_original_combined_file_build};
        use std::{fs, os::unix::fs::PermissionsExt};
        let tmp = tempfile::tempdir().unwrap();
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let root = OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
        let sources = [
            proof_source(&combined_text(b"x1", 4)),
            proof_source(&combined_text(b"y2", 4)),
        ];
        let a = prepare_own_original_combined_file_build(&sources[0]).unwrap();
        let b = prepare_own_original_combined_file_build(&sources[1]).unwrap();
        assert!(a.publish(&sources[1], &root, "wrong").is_err());
        assert!(a.publish(&sources[0], &root, "../wrong").is_err());
        assert!(a.publish(&sources[0].clone(), &root, "wrong").is_err());
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);
        a.publish(&sources[0], &root, "a").unwrap();
        b.publish(&sources[1], &root, "b").unwrap();
        let a_bytes = fs::read(tmp.path().join("a")).unwrap();
        let b_bytes = fs::read(tmp.path().join("b")).unwrap();
        assert_ne!(a_bytes, b_bytes);
        for name in ["a", "b"] {
            assert_eq!(
                fs::metadata(tmp.path().join(name))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o7777,
                0o500
            );
        }
        assert!(b.publish(&sources[1], &root, "a").is_err());
        assert_eq!(fs::read(tmp.path().join("a")).unwrap(), a_bytes);
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 2);
        for proof in &sources {
            assert!(rable_codegen::capture_own_original_file_admission_data(proof).is_err());
            #[cfg(feature = "own-o0-original-file-build")]
            assert!(rable_codegen::prepare_own_original_file_build(proof).is_err());
        }
        for source in [
            raw_text(b"x", 4),
            text(b"x", 4),
            standalone_utf8_text(b"x", 4),
            combined_text(b"x", 65),
            combined_text(b"../x", 4),
        ] {
            let proof = proof_source(&source);
            assert!(matches!(
                prepare_own_original_combined_file_build(&proof),
                Err(OwnO0Error::RouteRejected(_))
            ));
        }
    }

    #[test]
    fn original_combined_file_model_refuses_old_modes_capacity_and_duplicate_predicates_no_launch()
    {
        for source in [
            raw_text(b"x", 4),
            text(b"x", 4),
            standalone_utf8_text(b"x", 4),
            combined_text(b"x", 65),
            combined_text(b"../x", 4),
            combined_text(b"x", 4).replace("let valid_path: bool = file_path_valid(&name);", "let extra_valid: bool = file_path_valid(&name); let valid_path: bool = file_path_valid(&name);"),
        ] {
            let p = proof_source(&source);
            assert!(matches!(capture_own_original_combined_file_model(&p), Err(OwnO0Error::RouteRejected(_))));
        }
    }
}

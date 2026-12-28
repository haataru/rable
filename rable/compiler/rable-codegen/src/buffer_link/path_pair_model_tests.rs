//! Differential private file compiler: the host supplies only modeled
//! environment replies. Neither the compiler nor its output is launched.
use super::link_private_path_image;
use rable_logic::file_fold::{compare_path_image_transport, verify_path_image};
use rable_mir::pure_file_fold::lower_path_image_project;
use rable_semantics::{
    FileClosePolicy, FileOpenPolicy, model_closed_path_image_elf,
    path_image_transport::{
        PathImageRead, PathImageTransportPolicy, PathImageWrite, PathWriterCreate,
    },
};

mod source_project {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../rable-logic/tests/support/mini_path_project.rs"
    ));
}

#[test]
fn same_retained_compiler_decodes_runtime_file_sources_without_launch() {
    let compiler = link_private_path_image().expect("fixed linked compiler");
    let source = source_project::modules();
    let plan = lower_path_image_project(&source).expect("fixed original project");
    assert_eq!(plan.project_modules(), Some(source.as_slice()));
    let proof = std::sync::OnceLock::new();
    let (bytes, catalog) = compiler.checked_catalog().unwrap();
    let mut generated = Vec::new();
    for (input, diag, create) in [
        ("return 42;", 0, PathWriterCreate::Created),
        ("return 6*7;", 0, PathWriterCreate::Created),
        ("let a=7;return a*6;", 0, PathWriterCreate::Created),
        ("return a;", 2, PathWriterCreate::Created),
        ("return 42;", 135, PathWriterCreate::Exists),
    ] {
        let reads: Vec<_> = input
            .as_bytes()
            .chunks(7)
            .map(PathImageRead::Data)
            .chain([PathImageRead::Eof])
            .collect();
        let writes: Vec<_> = (0..39)
            .flat_map(|_| [PathImageWrite::Progress(3), PathImageWrite::Progress(5)])
            .collect();
        let policy = PathImageTransportPolicy {
            argc: 3,
            input: b"unit.rb",
            output: b"image.bin",
            open: Some(FileOpenPolicy::Opened),
            reads: &reads,
            reader_close: Some(FileClosePolicy::Closed),
            create: Some(create),
            writes: &writes,
            writer_close: Some(FileClosePolicy::Closed),
        };
        let observed = model_closed_path_image_elf(bytes, 5_000_000, catalog.plan(), policy)
            .unwrap_or_else(|e| panic!("fixed {input:?} {create:?}: {e}"));
        let verified =
            proof.get_or_init(|| verify_path_image(&plan).expect("exact source contracts"));
        compare_path_image_transport(verified, policy, &observed.transport).unwrap();
        assert_eq!(observed.exit_arg, Some(diag));
        assert!(observed.live_buffers.is_empty());
        if diag == 0 {
            assert_eq!(observed.ordinary_calls, 40);
            assert!(observed.transport.delivered.starts_with(b"\x7fELF"));
            assert!(!generated.contains(&observed.transport.delivered));
            generated.push(observed.transport.delivered);
        } else {
            assert!(!observed.transport.created);
            assert!(observed.transport.delivered.is_empty());
        }
        assert_eq!(compiler.checked_image().unwrap().0, bytes);
    }
    interrupted_file_schedules(bytes, catalog.plan(), proof.get().unwrap());
}

fn interrupted_file_schedules(
    image: &[u8],
    plan: &rable_semantics::PathImageMachinePlan,
    proof: &rable_logic::file_fold::VerifiedPathImage,
) {
    use PathImageRead::{Data, Eof};
    use PathImageWrite::{Progress, Zero};
    use rable_semantics::OpenFailure;
    use rable_semantics::path_image_transport::{PathImageStage as S, PathWriterReject};
    let good = [Data(b"return 42;"), Eof];
    let full = [Progress(8); 39];
    let base = PathImageTransportPolicy {
        argc: 3,
        input: b"unit.rb",
        output: b"image.bin",
        open: Some(FileOpenPolicy::Opened),
        reads: &good,
        reader_close: Some(FileClosePolicy::Closed),
        create: Some(PathWriterCreate::Created),
        writes: &full,
        writer_close: Some(FileClosePolicy::Closed),
    };
    let check = |label, policy: PathImageTransportPolicy<'_>, expected, words, prefix: &[u8]| {
        let obs = model_closed_path_image_elf(image, 5_000_000, plan, policy)
            .unwrap_or_else(|why| panic!("{label}: {why}"));
        compare_path_image_transport(proof, policy, &obs.transport)
            .unwrap_or_else(|why| panic!("{label}: {why}"));
        assert_eq!(obs.exit_arg, expected, "{label}");
        assert_eq!(obs.ordinary_calls, words, "{label}");
        assert_eq!(obs.transport.delivered, prefix, "{label}");
        obs.transport.stop
    };
    use rable_semantics::path_image_transport::PathImageTransportStop::Missing;
    for (name, p, exit) in [
        (
            "wrong arity",
            PathImageTransportPolicy { argc: 1, ..base },
            141,
        ),
        (
            "invalid input UTF-8",
            PathImageTransportPolicy {
                input: b"\xff",
                ..base
            },
            128,
        ),
        (
            "invalid output UTF-8",
            PathImageTransportPolicy {
                output: b"\xff",
                ..base
            },
            129,
        ),
        (
            "aliased input/output",
            PathImageTransportPolicy {
                output: base.input,
                ..base
            },
            130,
        ),
        (
            "input identity mismatch",
            PathImageTransportPolicy {
                open: Some(FileOpenPolicy::Deny(OpenFailure::ReadableIdentityMismatch)),
                ..base
            },
            131,
        ),
        (
            "read error followed by close error",
            PathImageTransportPolicy {
                reads: &[PathImageRead::Error],
                reader_close: Some(FileClosePolicy::Error),
                ..base
            },
            134,
        ),
    ] {
        check(name, p, Some(exit), 0, &[]);
    }
    let rejected = Some(PathWriterCreate::CreatedRejected(
        PathWriterReject::NotRegular,
    ));
    for (name, p, exit) in [
        (
            "zero followed by close failure",
            PathImageTransportPolicy {
                writes: &[Zero],
                writer_close: Some(FileClosePolicy::Error),
                ..base
            },
            139,
        ),
        (
            "error followed by close failure",
            PathImageTransportPolicy {
                writes: &[PathImageWrite::Error],
                writer_close: Some(FileClosePolicy::Error),
                ..base
            },
            139,
        ),
        (
            "created entry rejects policy",
            PathImageTransportPolicy {
                create: rejected,
                ..base
            },
            140,
        ),
        (
            "rejection close error",
            PathImageTransportPolicy {
                create: rejected,
                writer_close: Some(FileClosePolicy::Error),
                ..base
            },
            139,
        ),
    ] {
        check(name, p, Some(exit), 40, &[]);
    }
    for (name, p, stage, calls) in [
        (
            "missing open",
            PathImageTransportPolicy { open: None, ..base },
            S::ReadOpen,
            0,
        ),
        (
            "missing read",
            PathImageTransportPolicy { reads: &[], ..base },
            S::Read,
            0,
        ),
        (
            "missing reader close",
            PathImageTransportPolicy {
                reader_close: None,
                ..base
            },
            S::ReaderClose,
            0,
        ),
        (
            "missing create",
            PathImageTransportPolicy {
                create: None,
                ..base
            },
            S::CreateNew,
            40,
        ),
        (
            "missing write",
            PathImageTransportPolicy {
                writes: &[],
                ..base
            },
            S::Write,
            40,
        ),
        (
            "missing rejected private close",
            PathImageTransportPolicy {
                create: rejected,
                writer_close: None,
                ..base
            },
            S::WriterClose,
            40,
        ),
    ] {
        assert_eq!(check(name, p, None, calls, &[]), Missing(stage), "{name}");
    }
    let partial = [Progress(3), PathImageWrite::Error];
    check(
        "partial prefix survives write failure",
        PathImageTransportPolicy {
            writes: &partial,
            ..base
        },
        Some(138),
        40,
        b"\x7fEL",
    );
}

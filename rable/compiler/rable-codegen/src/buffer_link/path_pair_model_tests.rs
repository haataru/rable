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
}

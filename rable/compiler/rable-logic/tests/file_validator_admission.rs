use rable_logic::{FileValidatorProofError, verify_file_validator};
use rable_mir::byte_buffer::{Exit, Op, Operand as V};
use rable_mir::file_validator::FileValidatorOp as F;
use rable_mir::file_validator::{FileValidatorError, FileValidatorPlan, lower_source};

#[test]
fn all_supported_bounds_are_symbolic_not_concrete_data_enumeration() {
    for n in [0, 1, 64, 4096] {
        let p = FileValidatorPlan::canonical(b"input.txt", n).unwrap();
        let proof = verify_file_validator(&p).unwrap();
        assert_eq!(proof.plan(), &p);
        assert_eq!(proof.max_read_requests(), n + 1);
    }
    let mut p = FileValidatorPlan::canonical(b"a", 0).unwrap();
    p.limit = 4097;
    assert!(matches!(
        verify_file_validator(&p),
        Err(FileValidatorProofError::Structural(
            FileValidatorError::Bound
        ))
    ));
}

#[test]
fn invalid_literal_path_is_checked_not_a_host_open_assumption() {
    for path in [&[][..], &[0], &[0xff], &[0xc2], b"a\0b", &[b'a'; 32]] {
        let p = FileValidatorPlan::canonical(path, 1).unwrap();
        let proof = verify_file_validator(&p).unwrap();
        assert_eq!(&proof.plan().path, path);
    }
    let mut p = FileValidatorPlan::canonical(b"a", 1).unwrap();
    p.path = vec![b'a'; 33];
    assert!(matches!(
        verify_file_validator(&p),
        Err(FileValidatorProofError::Structural(
            FileValidatorError::PathBound
        ))
    ));
}

#[test]
fn proof_binds_the_actual_source_graph_and_exact_clauses() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/file-validator.rb");
    let parsed = rable_syntax::parse(source).unwrap();
    let plan = lower_source(&parsed).unwrap();
    let proof = verify_file_validator(&plan).unwrap();
    assert_eq!(proof.plan(), &plan);
    assert_eq!(proof.max_read_requests(), plan.limit + 1);
    let mut damaged = plan.clone();
    damaged.postconditions.pop();
    assert!(verify_file_validator(&damaged).is_err());
    let mut damaged = plan.clone();
    damaged.invariants.pop();
    assert!(verify_file_validator(&damaged).is_err());
}

#[test]
fn token_owns_an_exact_clone_not_mutable_caller_graph() {
    let mut p = FileValidatorPlan::canonical(b"test", 64).unwrap();
    let token = verify_file_validator(&p).unwrap();
    p.blocks[16].ops[0] = F::Base(Op::FileReadInto {
        file: p.ids.file,
        owner: p.ids.main,
        requested: V::U64(0),
        actual: p.ids.actual,
        status: p.ids.probe_status,
    });
    p.blocks[26].exit = Exit::Return(Some(V::U8(0)));
    assert!(verify_file_validator(&p).is_err());
    assert_ne!(token.plan(), &p);
    assert_eq!(token.plan().path, b"test");
}

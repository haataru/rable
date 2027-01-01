//! Non-test library entry; generated linked bytes are only decoded.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::model_experimental_own_bulk_stream_linked as model;
use rable_logic::{VerifiedBulkStreamLoop, verify_bounded_bulk_stream};
use rable_semantics::{
    bulk_stream_reference::{BulkResponse, Completion, Exit, Fault, Incomplete},
    byte_vec::ReserveOutcome,
    stream_machine::BulkPendingStop,
};
const SOURCE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");

fn proof(n: u64) -> VerifiedBulkStreamLoop {
    let source = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
    let plan = rable_mir::bulk_stream_loop::lower_source(&source).unwrap();
    verify_bounded_bulk_stream(&plan).unwrap()
}

#[test]
fn actual_nonfixture_bulk_linked_bytes_bind_runtime_and_original_finite_schedule() {
    use ReserveOutcome::Available;
    let original = proof(3);
    let schedule = [BulkResponse::Data(&[254]), BulkResponse::Data(&[0, 7])];
    let report = model(&original, Available, &schedule).unwrap();
    assert_eq!(
        report.source_report().completion,
        Completion::Returned(Exit::BoundReached)
    );
    assert_eq!(report.source_report().returned_length(), Some(3));
    assert_eq!(
        report.source_report().prefix.as_ref().unwrap().bytes,
        [254, 0, 7]
    );
    assert!(report.compared_cutpoints() > 5);
    assert_eq!(report.runtime_correspondence_counts().4, 520);
    assert!(report.runtime_correspondence_counts().0 >= 10);
    assert!(
        report
            .modeled_complete_image()
            .unwrap()
            .starts_with(b"\x7fELF")
    );
    report
        .check_binding(&original, Available, &schedule)
        .unwrap();
    let bytes = report.modeled_complete_image().unwrap();
    report
        .check_readback(&original, Available, &schedule, bytes)
        .unwrap();
    let mut altered = bytes.to_vec();
    altered[0] ^= 1;
    assert!(
        report
            .check_readback(&original, Available, &schedule, &altered)
            .is_err()
    );
    assert!(
        report
            .check_readback(&original.clone(), Available, &schedule, bytes)
            .is_err()
    );
    assert!(model(&original, ReserveOutcome::Unknown, &schedule).is_err());

    assert!(
        report
            .check_binding(&original.clone(), Available, &schedule)
            .is_err()
    );
    assert!(
        report
            .check_binding(&original, Available, &[BulkResponse::Data(&[254, 0, 7])])
            .is_err()
    );
    assert!(
        report
            .check_binding(&original, ReserveOutcome::Denied, &schedule)
            .is_err()
    );
}

#[test]
fn bulk_linked_model_preserves_partial_terminal_and_incomplete_owner_states() {
    use ReserveOutcome::{Available, Denied};
    let original = proof(5);
    let short = BulkResponse::Data(&[7, 0]);
    for (terminal, exit) in [
        (BulkResponse::Eof, Exit::Eof),
        (BulkResponse::Error, Exit::ReadError),
    ] {
        let r = model(
            &original,
            Available,
            &[short, terminal, BulkResponse::Data(&[55])],
        )
        .unwrap();
        assert_eq!(r.source_report().completion, Completion::Returned(exit));
        assert_eq!(r.source_report().returned_length(), Some(2));
        assert!(!r.source_report().owner_live && r.modeled_complete_image().is_some());
        assert_eq!(r.source_report().reads.len(), 2);
    }
    let missing = model(&original, Available, &[short]).unwrap();
    assert_eq!(
        missing.source_report().completion,
        Completion::Incomplete(Incomplete::MissingReadResponse)
    );
    assert!(missing.source_report().owner_live && missing.modeled_complete_image().is_none());
    let partial = missing.machine_trace();
    assert_eq!(partial.total, 2);
    assert_eq!(partial.reads.len(), 1);
    assert_eq!(
        (
            partial.reads[0].requested,
            partial.reads[0].actual,
            partial.reads[0].status
        ),
        (5, 2, 0)
    );
    assert_eq!(partial.reads[0].bytes, [7, 0]);
    assert_eq!(
        partial.pending,
        Some(BulkPendingStop::Missing {
            index: 1,
            requested: 3
        })
    );

    let malformed = model(
        &original,
        Available,
        &[short, BulkResponse::Data(&[1, 2, 3, 4])],
    )
    .unwrap();
    assert_eq!(
        malformed.source_report().completion,
        Completion::Fault(Fault::MalformedData {
            requested: 3,
            actual: 4
        })
    );
    assert!(malformed.source_report().owner_live && malformed.modeled_complete_image().is_none());
    assert_eq!(malformed.machine_trace().reads, partial.reads);
    assert_eq!(malformed.machine_trace().total, partial.total);
    assert_eq!(
        malformed.machine_trace().pending,
        Some(BulkPendingStop::Malformed {
            index: 1,
            requested: 3,
            actual: 4
        })
    );

    let denied = model(&original, Denied, &[BulkResponse::Data(&[55])]).unwrap();
    assert_eq!(
        denied.source_report().completion,
        Completion::Returned(Exit::AllocationDenied)
    );
    assert!(denied.source_report().reads.is_empty());
    assert!(model(&original, Available, &[BulkResponse::Eof; 8]).is_err());
}

//! Actual original proof preflight with retained nonexecuting image and
//! fixed regular-file expectations. No built ELF is launched.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::prepare_experimental_own_bulk_stream_native_preflight as prepare;
use rable_logic::{VerifiedBulkStreamLoop, verify_bounded_bulk_stream};
use rable_semantics::bulk_stream_reference::Exit;

const SOURCE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");

fn proof(n: u64) -> VerifiedBulkStreamLoop {
    let source = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
    let plan = rable_mir::bulk_stream_loop::lower_source(&source).unwrap();
    verify_bounded_bulk_stream(&plan).unwrap()
}

#[test]
fn actual_held_bulk_preflight_covers_nonfixture_full_and_short_regular_input() {
    let original = proof(257);
    let preflight = prepare(&original).unwrap();
    assert_eq!(preflight.modeled_row_counts(), (9, 3, 2));
    let cases = preflight.regular_file_expectations();
    assert_eq!(cases.len(), 3);
    assert_eq!(
        cases
            .iter()
            .map(|c| (
                c.expected_exit,
                c.input_bytes,
                c.expected_full_return,
                c.expected_linux_status,
                c.expected_consumed_offset,
                c.modeled_completed_reads
            ))
            .collect::<Vec<_>>(),
        [
            (Exit::BoundReached, 258, 257, 1, 257, 1),
            (Exit::Eof, 0, 0, 0, 0, 1),
            (Exit::Eof, 128, 128, 128, 128, 2),
        ]
    );
    preflight.replay_preflight(&original).unwrap();
    assert!(preflight.replay_preflight(&original.clone()).is_err());
    assert!(preflight.replay_preflight(&proof(256)).is_err());
}

#[test]
fn exact_zero_and_single_byte_preflight_stops_without_inventing_reads() {
    let zero = proof(0);
    let preflight = prepare(&zero).unwrap();
    assert_eq!(preflight.modeled_row_counts(), (2, 0, 0));
    assert!(preflight.modeled_partial_faults().is_empty());
    let cases = preflight.regular_file_expectations();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0].expected_exit, Exit::BoundReached);
    assert_eq!(
        (
            cases[0].input_bytes,
            cases[0].expected_full_return,
            cases[0].expected_consumed_offset,
            cases[0].modeled_completed_reads
        ),
        (1, 0, 0, 0)
    );

    let one = proof(1);
    let preflight = prepare(&one).unwrap();
    assert_eq!(preflight.modeled_row_counts(), (4, 1, 2));
    assert!(preflight.modeled_partial_faults().is_empty());
    let cases = preflight.regular_file_expectations();
    assert_eq!(cases.len(), 2);
    assert_eq!(
        (
            cases[0].expected_consumed_offset,
            cases[0].expected_linux_status
        ),
        (1, 1)
    );
    assert_eq!(
        (
            cases[1].expected_consumed_offset,
            cases[1].expected_linux_status
        ),
        (0, 0)
    );
}

#[test]
fn same_held_bulk_preflight_preserves_multiple_initialized_prefix_fault_boundaries() {
    let source = proof(17);
    let preflight = prepare(&source).unwrap();
    // Existing catalog remains unchanged. The additional six actual
    // malformed-after-progress rows are an explicit separate claim.
    assert_eq!(preflight.modeled_row_counts(), (7, 2, 2));
    assert_eq!(
        preflight
            .modeled_partial_faults()
            .iter()
            .map(|r| (
                r.initialized_prefix,
                r.completed_calls,
                r.pending_requested,
                r.malformed_count
            ))
            .collect::<Vec<_>>(),
        [
            (1, 1, 16, 0),
            (1, 1, 16, 17),
            (8, 2, 9, 0),
            (8, 2, 9, 10),
            (16, 2, 1, 0),
            (16, 2, 1, 2),
        ]
    );
    preflight.replay_preflight(&source).unwrap();

    // Coincident prefix positions deduplicate, not inflate the count.
    let tiny = proof(2);
    let preflight = prepare(&tiny).unwrap();
    assert_eq!(preflight.modeled_partial_faults().len(), 2);
}

//! Exact original CLI Validate abstract matrix on one held original image.
//! No generated native executable is launched and no CLI/default changed.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::{
    OwnBulkStreamValidatePhase as Phase,
    prepare_experimental_own_bulk_stream_native_preflight as prepare,
};
use rable_logic::{VerifiedBulkStreamLoop, verify_bounded_bulk_stream};
use rable_semantics::byte_vec::ReserveOutcome;

const SOURCE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");

fn proof(n: u64) -> VerifiedBulkStreamLoop {
    let source = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
    let plan = rable_mir::bulk_stream_loop::lower_source(&source).unwrap();
    verify_bounded_bulk_stream(&plan).unwrap()
}

#[test]
fn legacy_validate_exact_regular_lengths_chunks_and_reserve_policies_on_held_image() {
    let p = proof(257);
    let matrix = prepare(&p).unwrap();
    let rows = matrix.legacy_validate_observations();
    let mut phases: Vec<_> = [0, 1, 7, 63, 64, 128, 255, 256, 257, 258]
        .into_iter()
        .map(Phase::RegularFileLength)
        .collect();
    phases.push(Phase::WrongDirection);
    phases.extend([
        Phase::Partial {
            end: 257,
            read_error: false,
        },
        Phase::Partial {
            end: 257,
            read_error: true,
        },
        Phase::Partial {
            end: 128,
            read_error: false,
        },
        Phase::Partial {
            end: 128,
            read_error: true,
        },
    ]);
    assert_eq!(rows.len(), 30);
    for (i, (pair, phase)) in rows.chunks_exact(2).zip(phases).enumerate() {
        let [denied, available] = pair else {
            panic!("policy pair")
        };
        assert_eq!((denied.ordinal, available.ordinal), (2 * i, 2 * i + 1));
        assert_eq!((denied.phase, available.phase), (phase, phase));
        assert_eq!(
            (denied.reserve, available.reserve),
            (ReserveOutcome::Denied, ReserveOutcome::Available)
        );
        assert_eq!(
            (
                denied.modeled_full_return,
                denied.modeled_completed_calls,
                denied.modeled_initialized_bytes
            ),
            (0, 0, 0)
        );
        let (expected, calls) = match phase {
            Phase::RegularFileLength(len) if len >= 257 => (257, 1),
            Phase::RegularFileLength(0) | Phase::WrongDirection => (0, 1),
            Phase::RegularFileLength(len) => (len, 2),
            Phase::Partial { end: 257, .. } => (257, 3),
            Phase::Partial { end: 128, .. } => (128, 4),
            _ => panic!("unexpected source-derived CLI phase"),
        };
        assert_eq!(
            (
                available.modeled_full_return,
                available.modeled_linux_status,
                available.modeled_initialized_bytes,
                available.modeled_completed_calls
            ),
            (expected, expected as u8, expected, calls)
        );
    }
    assert_eq!(matrix.modeled_row_counts(), (9, 3, 2)); // old fixed catalog unchanged
    assert_eq!(matrix.modeled_partial_faults().len(), 6); // separate malformed coverage
    matrix.replay_preflight(&p).unwrap();
}

#[test]
fn zero_bound_legacy_validate_keeps_both_reserves_and_duplicate_partial_controls() {
    let p = proof(0);
    let matrix = prepare(&p).unwrap();
    let rows = matrix.legacy_validate_observations();
    assert_eq!(rows.len(), 26);
    for pair in rows.chunks_exact(2) {
        assert_eq!(
            (pair[0].reserve, pair[1].reserve),
            (ReserveOutcome::Denied, ReserveOutcome::Available)
        );
        assert_eq!(pair[0].phase, pair[1].phase);
        for r in pair {
            assert_eq!(
                (
                    r.modeled_full_return,
                    r.modeled_linux_status,
                    r.modeled_initialized_bytes,
                    r.modeled_completed_calls
                ),
                (0, 0, 0, 0)
            );
        }
    }
    let partial: Vec<_> = rows
        .iter()
        .filter(|r| matches!(r.phase, Phase::Partial { .. }))
        .map(|r| r.phase)
        .collect();
    assert_eq!(
        partial,
        [
            Phase::Partial {
                end: 0,
                read_error: false
            },
            Phase::Partial {
                end: 0,
                read_error: false
            },
            Phase::Partial {
                end: 0,
                read_error: true
            },
            Phase::Partial {
                end: 0,
                read_error: true
            },
            Phase::Partial {
                end: 0,
                read_error: false
            },
            Phase::Partial {
                end: 0,
                read_error: false
            },
            Phase::Partial {
                end: 0,
                read_error: true
            },
            Phase::Partial {
                end: 0,
                read_error: true
            },
        ]
    );
}

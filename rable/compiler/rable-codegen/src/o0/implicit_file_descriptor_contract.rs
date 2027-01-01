//! Source/ABI-side lifecycle contract for the original implicit File owner.
//! Input events are observations of the retained ELF, never inferred calls.
//! Compare the whole sequence, not merely counts, final live bits or exit code.
use rable_semantics::{
    DescriptorEvent, DescriptorRole, FileClosePolicy, FileOpenOutcome, OpenFailure,
};

use DescriptorEvent::{Acquired, Released};
use DescriptorRole::{Directory, Probe, Readable};

const P: DescriptorEvent = Acquired(Probe);
const D: DescriptorEvent = Acquired(Directory);
const R: DescriptorEvent = Acquired(Readable);
const fn end(role: DescriptorRole, success: bool) -> DescriptorEvent {
    Released { role, success }
}
const CP: DescriptorEvent = end(Probe, true);
const CD: DescriptorEvent = end(Directory, true);
const CR: DescriptorEvent = end(Readable, true);
const FP: DescriptorEvent = end(Probe, false);
const FD: DescriptorEvent = end(Directory, false);
const FR: DescriptorEvent = end(Readable, false);

/// `open_regular` in the compiler-owned linux-buffer runtime acquires
/// probe, directory, readable in order. Early exits drop live locals in
/// reverse declaration order. After successful identity/filesystem checks
/// it instead explicitly closes directory, then probe, even if the first
/// close failed. Only then can it publish the readable handle. This
/// distinction is observable despite identical final liveness and deny code.
pub(in crate::o0) fn matches_snapshot(
    open: Option<FileOpenOutcome>,
    close: Option<FileClosePolicy>,
    observed: &[DescriptorEvent],
    live: [bool; 3],
) -> bool {
    use OpenFailure::*;
    let (events, readable_live): (&[DescriptorEvent], bool) = match (open, close) {
        (None, None) => (&[], false),
        (Some(FileOpenOutcome::Denied(f)), None) => match f {
            ProbeOpen => (&[], false),
            ProbeStat
            | ProbeMissingMask
            | ProbeNotRegular
            | ProbeFilesystem
            | ProbeUnsupportedFilesystem
            | DirectoryOpen => (&[P, CP], false),
            DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen => {
                (&[P, D, CD, CP], false)
            }
            ReadableStat
            | ReadableMissingMask
            | ReadableNotRegular
            | ReadableIdentityMismatch
            | ReadableFilesystem
            | ReadableUnsupportedFilesystem => (&[P, D, R, CR, CD, CP], false),
            DirectoryClose => (&[P, D, R, FD, CP, CR], false),
            ProbeClose => (&[P, D, R, CD, FP, CR], false),
        },
        (Some(FileOpenOutcome::Opened), None) => (&[P, D, R, CD, CP], true),
        (Some(FileOpenOutcome::Opened), Some(FileClosePolicy::Closed)) => {
            (&[P, D, R, CD, CP, CR], false)
        }
        (Some(FileOpenOutcome::Opened), Some(FileClosePolicy::Error)) => {
            (&[P, D, R, CD, CP, FR], false)
        }
        // An internal cleanup (even a failed close) is not file_close.
        (None | Some(FileOpenOutcome::Denied(_)), Some(_)) => return false,
    };
    observed == events && live == [false, false, readable_live]
}

#[cfg(test)]
mod tests {
    use super::*;
    use OpenFailure::*;

    #[test]
    fn original_file_denial_descriptor_order_is_not_just_release_balance() {
        let cases: &[(&[OpenFailure], &[DescriptorEvent])] = &[
            (&[ProbeOpen], &[]),
            (
                &[
                    ProbeStat,
                    ProbeMissingMask,
                    ProbeNotRegular,
                    ProbeFilesystem,
                    ProbeUnsupportedFilesystem,
                    DirectoryOpen,
                ],
                &[P, CP],
            ),
            (
                &[DirectoryFilesystem, DirectoryWrongFilesystem, ReadableOpen],
                &[P, D, CD, CP],
            ),
            (
                &[
                    ReadableStat,
                    ReadableMissingMask,
                    ReadableNotRegular,
                    ReadableIdentityMismatch,
                    ReadableFilesystem,
                    ReadableUnsupportedFilesystem,
                ],
                &[P, D, R, CR, CD, CP],
            ),
            (&[DirectoryClose], &[P, D, R, FD, CP, CR]),
            (&[ProbeClose], &[P, D, R, CD, FP, CR]),
        ];
        for failure in OpenFailure::ALL {
            let matching: Vec<_> = cases
                .iter()
                .filter(|(stages, _)| stages.contains(&failure))
                .collect();
            assert_eq!(matching.len(), 1);
            let (_, exact) = *matching[0];
            let stage = Some(FileOpenOutcome::Denied(failure));
            let accepts =
                |trace: &[DescriptorEvent]| matches_snapshot(stage, None, trace, [false; 3]);
            assert!(accepts(exact), "{failure:?}");
            assert!(!matches_snapshot(
                stage,
                Some(FileClosePolicy::Closed),
                exact,
                [false; 3]
            ));
            assert!(!matches_snapshot(stage, None, exact, [false, false, true]));
            // No reordering, duplication, truncation or relabelled release
            // status, even if the last syscall and source return still agree.
            for i in 0..exact.len() {
                let mut bad = exact.to_vec();
                bad.remove(i);
                assert!(!accepts(&bad));
                let mut bad = exact.to_vec();
                bad.insert(i, exact[i]);
                assert!(!accepts(&bad));
                if let Released { role, success } = exact[i] {
                    let mut bad = exact.to_vec();
                    bad[i] = end(role, !success);
                    assert!(!accepts(&bad));
                }
                for j in i + 1..exact.len() {
                    let mut bad = exact.to_vec();
                    bad.swap(i, j);
                    assert!(!accepts(&bad));
                }
            }
        }
    }

    #[test]
    fn original_file_missing_close_keeps_readable_no_cleanup() {
        let stage = Some(FileOpenOutcome::Opened);
        let ready = [P, D, R, CD, CP];
        assert!(matches_snapshot(stage, None, &ready, [false, false, true]));
        assert!(!matches_snapshot(stage, None, &ready, [false; 3]));
        assert!(!matches_snapshot(
            stage,
            None,
            &[P, D, R, CD, CP, CR],
            [false; 3]
        ));
        for (close, last) in [(FileClosePolicy::Closed, CR), (FileClosePolicy::Error, FR)] {
            assert!(matches_snapshot(
                stage,
                Some(close),
                &[P, D, R, CD, CP, last],
                [false; 3]
            ));
            assert!(!matches_snapshot(
                stage,
                Some(close),
                &ready,
                [false, false, true]
            ));
        }
    }
}

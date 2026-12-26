use rable_logic::file_prefix_composite::{
    CompositeCase, CompositeReturn, FilePrefixCompositeProofError, verify_file_prefix_composite,
};
use rable_logic::file_prefix_rule::{CloseOutcome, Reason};
use rable_logic::pure_prefix_continuation::{PurePrefixContinuationError, TransportStatus};
use rable_mir::file_prefix_composite::{
    CheckedFilePrefixComposite, check_file_prefix_composite_source,
};

const ACQUIRE: &str =
    include_str!("../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
const ENTRY: &str =
    include_str!("../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
fn source(n: u64) -> String {
    format!("{ACQUIRE}\n{ENTRY}")
        .replace("\r\n", "\n")
        .replace(
            "vec_try_reserve(&mut main_bytes, 16)",
            &format!("vec_try_reserve(&mut main_bytes, {n})"),
        )
        .replace("total < 16", &format!("total < {n}"))
        .replace("total <= 16", &format!("total <= {n}"))
        .replace(
            "proof_cap(&main_bytes) == 16",
            &format!("proof_cap(&main_bytes) == {n}"),
        )
        .replace("16 - total", &format!("{n} - total"))
        .replace("total == 16", &format!("total == {n}"))
}
fn checked(source: &str) -> CheckedFilePrefixComposite {
    check_file_prefix_composite_source(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn failed_proof(source: &str) {
    // Real selected source and well-typed projection must succeed. The
    // independent ordinary wrapper proof, not a syntax check, must fail.
    let source = checked(source);
    assert!(matches!(
        verify_file_prefix_composite(&source),
        Err(FilePrefixCompositeProofError::Continuation(
            PurePrefixContinuationError::Ordinary(_)
        ))
    ));
}
fn err(
    reason: Reason,
    close: Option<CloseOutcome>,
    code: TransportStatus,
    result: u8,
) -> CompositeCase {
    CompositeCase {
        reason,
        close,
        returned: CompositeReturn::Transport { code, result },
    }
}
fn app(reason: Reason, n: u64) -> CompositeCase {
    CompositeCase {
        reason,
        close: Some(CloseOutcome::Closed),
        returned: CompositeReturn::Application {
            max_used: n,
            max_result: 127,
        },
    }
}

#[test]
fn exact_source_composition_proves_all_reachable_terminal_families_at_zero_and_nonzero_bounds() {
    use CloseOutcome::{Closed, Error};
    use Reason::*;
    use TransportStatus::{AllocationDenied, CloseError, OpenDenied as Open, Oversize, ReadError};
    for n in [0, 1, 16] {
        let source = checked(&source(n));
        let proof = verify_file_prefix_composite(&source).unwrap();
        assert_eq!(proof.source(), &source);
        assert_eq!(proof.acquisition().plan().limit, n);
        assert_eq!(proof.acquisition().max_read_requests(), n + 1);
        assert_eq!(proof.continuation().plan().limit(), n);
        assert_eq!(proof.continuation().plan().entry_name(), "analyze");
        // Independent expected terminal matrix; no observed schedules enter
        // the proof or determine which symbolic outcomes must be covered.
        let mut want = vec![
            err(PathReserveDenied, None, AllocationDenied, 133),
            err(OpenDenied, None, Open, 131),
            err(ProbeReserveDenied, Some(Closed), AllocationDenied, 133),
            err(ProbeReserveDenied, Some(Error), CloseError, 135),
            err(ProbeData, Some(Closed), Oversize, 132),
            err(ProbeData, Some(Error), CloseError, 135),
            app(ProbeEof, n),
            err(ProbeEof, Some(Error), CloseError, 135),
            err(ProbeError, Some(Closed), ReadError, 130),
            err(ProbeError, Some(Error), CloseError, 135),
        ];
        if n > 0 {
            want.extend([
                err(MainReserveDenied, Some(Closed), AllocationDenied, 133),
                err(MainReserveDenied, Some(Error), CloseError, 135),
                app(MainEof, n),
                err(MainEof, Some(Error), CloseError, 135),
                err(MainError, Some(Closed), ReadError, 130),
                err(MainError, Some(Error), CloseError, 135),
            ]);
        }
        assert_eq!(proof.cases().len(), want.len());
        for c in want {
            assert_eq!(proof.cases().iter().filter(|case| **case == c).count(), 1);
        }
        assert!(
            proof
                .continuation()
                .findings()
                .iter()
                .all(|finding| finding.verdict == rable_logic::Verdict::Proved)
        );
    }
}

#[test]
fn actual_ordinary_helper_contract_must_cover_the_whole_acquisition_domain() {
    let text = source(16);
    failed_proof(&text.replace("requires { used <= 16 }", "requires { used <= 1 }"));
    // Even for the zero-length input the wrapper conservatively admits
    // arbitrary words. A new stronger helper precondition is not assumed.
    failed_proof(&source(0).replace("requires { used <= 16 }", "requires { lo == 0 }"));
    failed_proof(&text.replace("ensures { result <= 3 }", "ensures { result == 0 }"));
    failed_proof(
        &text
            .replace("ensures { result <= 3 }", "ensures { result <= 255 }")
            .replace("return 3;", "return 128;"),
    );
}

#[test]
fn different_actual_helper_can_use_full_low_status_range_without_fixed_result() {
    let text = source(16).replace("ensures { result <= 3 }", "ensures { result <= 127 }");
    // Replace only the selected pure function, not another transport code.
    let text = text.replace(
        "if lo < hi { return 2; }\n    return 3;",
        "if lo < hi { return 126; }\n    return 127;",
    );
    assert!(text.contains("return 127;"));
    let source = checked(&text);
    let proof = verify_file_prefix_composite(&source).unwrap();
    // Pure reference observations only corroborate actual helper selection;
    // the constructor proves the ordinary wrapper independently of them.
    for (lo, hi, expected) in [(0, 1, 126), (1, 0, 127), (1, 1, 1)] {
        assert_eq!(
            proof
                .continuation()
                .interpret_words(lo, hi, 16)
                .unwrap()
                .value(),
            expected
        );
    }
}

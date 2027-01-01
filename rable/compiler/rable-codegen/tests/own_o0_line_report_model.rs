#![cfg(all(
    feature = "own-o0-line-report-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, compile_experimental_own_line_report_linked, validate_experimental_own_line_report,
};
use rable_logic::LineReportStatusProof;
use rable_mir::RawModuleUnit;

fn proof(source: &str) -> LineReportStatusProof {
    let source = rable_mir::pure_line_output::lower_project(vec![RawModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_project_module(source).unwrap(),
    }])
    .unwrap();
    rable_logic::prove_line_report_status(rable_logic::verify_pure_line_output(&source).unwrap())
        .unwrap()
}

const ROOT: &str = r#"
struct Reply {lo:u64, hi:u64, used:u64, status:u8}
#[verified]
fn main() -> Reply effects [Io]
    ensures { result.used <= 16 }
    ensures { result.status <= 4 }
{
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    return new Reply {lo,hi,used,status:kind};
}
"#;

#[test]
fn normal_library_report_observes_partial_failures_and_exact_incomplete_schedule() {
    // Different source/length from raw echo, with a different write ledger.
    let p = proof(&ROOT.replace(
        "return new Reply {lo,hi,used,status:kind};",
        "return new Reply {lo:65,hi:0,used:1,status:kind};",
    ));
    let report = validate_experimental_own_line_report(&p).unwrap();
    assert_eq!(report.modeled_complete_cases, 1863);
    assert_eq!(report.modeled_write_failure_cases, 2);
    assert_eq!(report.modeled_incomplete_write_cases, 1);
    assert_eq!(report.modeled_incomplete_read_cases, 2);
    assert_eq!(report.modeled_callback_returns, 8 * (1863 + 2));
}

#[test]
fn normal_library_report_uses_original_aggregate_source_and_varying_extent() {
    let p = proof(&ROOT.replace(
        "return new Reply {lo,hi,used,status:kind};",
        "return new Reply {lo:hi,hi:lo,used,status:kind};",
    ));
    let report = validate_experimental_own_line_report(&p).unwrap();
    assert_eq!(report.modeled_complete_cases, 1863);
    assert_eq!(report.modeled_write_failure_cases, 272);
    assert_eq!(report.modeled_incomplete_write_cases, 136);
    assert_eq!(report.modeled_incomplete_read_cases, 2);
    assert_eq!(report.modeled_callback_returns, 8 * (1863 + 272));
}

#[test]
fn normal_library_report_retains_distinct_linked_images_for_equal_line_semantics() {
    use rable_semantics::bounded_line_reference::ReadOutcome;
    let a = proof(ROOT);
    let alternative = format!(
        "{}\n{}",
        "#[verified] #[total] fn passthrough(x:u64)->u64 ensures{result==x}{return x;}",
        ROOT.replace(
            "return new Reply {lo,hi,used,status:kind};",
            "let saved:u64=passthrough(lo); return new Reply {lo:saved,hi,used,status:kind};",
        )
    );
    let b = proof(&alternative);
    let detached = proof(ROOT);
    let aa = compile_experimental_own_line_report_linked(&a).unwrap();
    let bb = compile_experimental_own_line_report_linked(&b).unwrap();
    aa.check_binding(&a).unwrap();
    bb.check_binding(&b).unwrap();
    assert!(matches!(
        aa.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        aa.check_binding(&b),
        Err(OwnO0Error::BindingRejected(_))
    ));
    // A public caller supplies abstract replies, never alternate machine
    // bytes. The exact original retained proof is still required even for
    // a nonterminal observation. A real LF on empty input is a completion.
    let read = aa
        .observe_missing_reply(&a, &[ReadOutcome::Byte(0xff)], &[])
        .unwrap();
    assert!(
        matches!(read, rable_semantics::LineReportMissing::Read { reads, .. }
        if reads == [rable_semantics::Stdin::Byte(0xff)])
    );
    assert!(matches!(
        aa.observe_missing_reply(&b, &[], &[]),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        aa.observe_missing_reply(&a, &[ReadOutcome::Byte(10)], &[]),
        Err(OwnO0Error::ModelRejected(_))
    ));
    assert_eq!(aa.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_eq!(bb.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_ne!(aa.bytes(), bb.bytes());
    assert_eq!(aa.report(), bb.report());
    for r in [aa.report(), bb.report()] {
        assert_eq!(r.modeled_complete_cases, 1863);
        assert_eq!(r.modeled_write_failure_cases, 272);
        assert_eq!(r.modeled_incomplete_write_cases, 136);
        assert_eq!(r.modeled_incomplete_read_cases, 2);
        assert_eq!(r.modeled_callback_returns, 8 * (1863 + 272));
    }
    // Equality is established from both original sources, not from only the
    // case counts (different output bytes can have the same counts).
    let mut count = 0;
    for row in include_str!("../src/line_schedules.tsv").lines() {
        let (hex, end) = row.split_once('\t').unwrap();
        let mut reads = (0..hex.len())
            .step_by(2)
            .map(|i| ReadOutcome::Byte(u8::from_str_radix(&hex[i..i + 2], 16).unwrap()))
            .collect::<Vec<_>>();
        reads.push(match end {
            "eof" => ReadOutcome::Eof,
            "error" => ReadOutcome::Error,
            _ => panic!("unexpected original schedule"),
        });
        let ar = a.source().interpret(&reads).unwrap();
        let br = b.source().interpret(&reads).unwrap();
        assert_eq!(ar.input(), br.input());
        let (ao, bo) = (ar.output(), br.output());
        assert_eq!(
            (ao.lo(), ao.hi(), ao.used(), ao.status()),
            (bo.lo(), bo.hi(), bo.used(), bo.status())
        );
        count += 1;
    }
    assert_eq!(count, 1863);
}

#![cfg(all(
    feature = "own-o0-line-report-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::validate_experimental_own_line_report;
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

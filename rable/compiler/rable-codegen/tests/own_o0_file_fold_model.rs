//! Normal register-only proof-bound FileFold/Report finite model reports.
//! No generated process, artifact or user output-path API.
#![cfg(all(
    feature = "own-o0-file-fold-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    validate_experimental_own_file_fold_model, validate_experimental_own_file_report_model,
};
use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};

const FOLD: &str = r#"
struct State{count:u64}
#[verified] #[total] fn fold_init()->State{return new State{count:0};}
#[verified] #[total] fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096} requires{used>=1 && used<=16}
{let mut count:u64=s.count+used;if count>4096{count=4096;}return new State{count:count};}
#[verified] #[total] fn fold_finish(s:State)->u8 ensures{result<=127}{return 23;}
"#;

#[test]
fn normal_register_fold_original_distinct_sources_and_inconclusive_cases_no_launch() {
    for (n, status) in [(0, 23), (17, 71)] {
        let src = FOLD.replace("return 23;", &format!("return {status};"));
        let original = lower_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&original, n).unwrap();
        let model = validate_experimental_own_file_fold_model(&proof).unwrap();
        model.check_fold_proof(&proof).unwrap();
        assert_eq!(model.limit(), n);
        let (apps, transports, writes, controls) = model.case_counts();
        assert!(apps > 0 && transports > 0 && model.roots() > 0 && model.instructions() > 0);
        assert_eq!((writes, controls, model.max_output_bytes()), (0, 2, 0));
        assert!(model.exits().contains(&status));
        assert_eq!(model.ranked_backedges(), 0);
        assert!(
            model
                .check_fold_proof(&verify_fixed_file_fold(&original, n).unwrap())
                .is_err()
        );
    }
}

#[test]
fn normal_register_report_distinct_sources_exact_output_and_write_control_counts_no_launch() {
    let fold_plan = lower_standalone(&rable_syntax::parse(FOLD).unwrap()).unwrap();
    let fold = verify_fixed_file_fold(&fold_plan, 17).unwrap();
    for (used, lo) in [(0, 0), (2, 19279)] {
        let src = format!(
            r#"{FOLD}
struct Report{{lo:u64,hi:u64,used:u64}}
#[verified] #[total] fn fold_report(s:State)->Report{{return new Report{{lo:{lo},hi:0,used:{used}}};}}"#
        );
        let original = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let proof = verify_fixed_file_fold_report(&original, 17).unwrap();
        let model = validate_experimental_own_file_report_model(&proof).unwrap();
        model.check_report_proof(&proof).unwrap();
        let (apps, transports, writes, controls) = model.case_counts();
        assert!(apps > 0 && transports > 0 && model.roots() > 0 && model.instructions() > 0);
        assert_eq!(model.limit(), 17);
        assert_eq!(
            (writes, controls, model.max_output_bytes()),
            (2 * used, 2 + usize::from(used > 0), used)
        );
        assert!(model.exits().contains(&23));
        assert_eq!(model.exits().contains(&136), used > 0);
        assert!(model.check_fold_proof(&fold).is_err());
        assert!(
            model
                .check_report_proof(&verify_fixed_file_fold_report(&original, 17).unwrap())
                .is_err()
        );
    }
}

#[test]
fn normal_register_fold_rejects_false_proof_and_original_stack12_without_retry() {
    let bad = FOLD.replace("result<=127", "result==0");
    let p = lower_standalone(&rable_syntax::parse(&bad).unwrap()).unwrap();
    assert!(verify_fixed_file_fold(&p, 17).is_err());
    let eight_state = include_str!("../src/byte_buffer/file_fold_model_cases.rs")
        .split_once("pub(super) const SOURCE: &str = r#\"")
        .unwrap()
        .1
        .split_once("\"#;")
        .unwrap()
        .0;
    let original = lower_standalone(&rable_syntax::parse(eight_state).unwrap()).unwrap();
    let proof = verify_fixed_file_fold(&original, 17).unwrap();
    let failure = validate_experimental_own_file_fold_model(&proof).unwrap_err();
    assert!(
        failure.contains("register") || failure.contains("first FileFold machine subset"),
        "{failure}"
    );
}

#[cfg(test)]
use super::*;
pub(crate) use crate::file_fold_report_compare::compare_report;
#[cfg(test)]
use rable_logic::file_fold::WRITE_FAILURE_STATUS;
#[cfg(test)]
use rable_semantics::{
    FileFoldReportObservation, FileValidatorPolicy, ReportWriteReply,
    bounded_file_report_reference::WriteReply,
};

#[test]
fn report_comparator_synthetic_output_rejects_wrong_words_responses_and_combined_exit() {
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::lower_report_standalone;
    use rable_semantics::{
        FileClosePolicy, FileFoldFrame, FileOpenPolicy, FileValidatorRead, ReportWriteObservation,
        file_validator_reference::{
            CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
        },
        model_closed_file_fold_elf,
    };
    const SOURCE: &str = r#"
struct State{count:u64}
struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total]
fn fold_init()->State{return new State{count:0};}
#[verified] #[total]
fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096}
    requires{used>=1 && used<=16}
{
    let mut count:u64=s.count+used;
    if count>4096 {count=4096;}
    return new State{count:count};
}
#[verified] #[total]
fn fold_finish(s:State)->u8 ensures{result==42} {return 42;}
#[verified] #[total]
fn fold_report(s:State)->Report{return new Report{lo:19279,hi:18446744073709551615,used:2};}
"#;
    let plan = lower_report_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let proof = verify_fixed_file_fold_report(&plan, 17).unwrap();
    let old = verify_fixed_file_fold(plan.fold(), 17).unwrap();
    let (image, frame) = object::image(&old).unwrap();
    let frame = FileFoldFrame {
        frame_size: frame.frame_size,
        slot_offset: frame.slot_offset,
        state_types: frame.state_types,
        read_site: frame.read_site,
        init_site: frame.init_site,
        step_site: frame.step_site,
        finish_site: frame.finish_site,
    };
    let data = [1; 17];
    let reads = [FileValidatorRead::Data(&data), FileValidatorRead::Eof];
    let p = FileValidatorPolicy {
        max_bytes: 17,
        open: FileOpenPolicy::Opened,
        reads: &reads,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: 4096,
    };
    let reference_reads = [ReadResponse::Data(&data), ReadResponse::Eof];
    let schedule = Schedule {
        path_reserve: ReserveOutcome::Available,
        main_reserve: ReserveOutcome::Available,
        probe_reserve: ReserveOutcome::Available,
        open: OpenResponse::Opened,
        reads: &reference_reads,
        close: CloseResponse::Closed,
        release: ReleaseOutcome::Released,
    };
    let fold = model_closed_file_fold_elf(&image, 5_000_000, p, &frame).unwrap();
    // Only the old fold is really decoded here. The following report words
    // and events are deliberately synthetic: this tests the comparison
    // rejection logic, not the new reporter's machine behavior.
    for (write_replies, decoded_replies, code) in [
        (
            vec![WriteReply::Progress(1), WriteReply::Progress(1)],
            vec![ReportWriteReply::Success, ReportWriteReply::Success],
            42,
        ),
        (
            vec![WriteReply::Progress(1), WriteReply::Error],
            vec![ReportWriteReply::Success, ReportWriteReply::Error],
            WRITE_FAILURE_STATUS,
        ),
        (
            vec![WriteReply::ZeroProgress],
            vec![ReportWriteReply::ZeroProgress],
            WRITE_FAILURE_STATUS,
        ),
    ] {
        let reference = proof.interpret(schedule, &write_replies).unwrap();
        let mut synthetic = FileFoldReportObservation {
            fold: fold.clone(),
            words: Some([19279, u64::MAX, 2]),
            writes: b"OK"
                .iter()
                .zip(decoded_replies)
                .map(|(&byte, reply)| ReportWriteObservation { byte, reply })
                .collect(),
            unused_writes: 0,
        };
        synthetic.fold.file.elf.exit = code;
        synthetic.fold.file.elf.exit_arg = u64::from(code);
        compare_report(p, &reference, &synthetic).unwrap();
        let saved = synthetic.words;
        synthetic.words = Some([0, u64::MAX, 2]);
        assert!(compare_report(p, &reference, &synthetic).is_err());
        synthetic.words = saved;
        let saved = synthetic.writes[0].byte;
        synthetic.writes[0].byte ^= 1;
        assert!(compare_report(p, &reference, &synthetic).is_err());
        synthetic.writes[0].byte = saved;
        synthetic.fold.file.elf.exit_arg = 0;
        assert!(compare_report(p, &reference, &synthetic).is_err());
    }
}

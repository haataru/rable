#![cfg(all(
    feature = "own-o0-stream-report-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, compile_experimental_own_stream_report_linked,
    validate_experimental_own_stream_report,
};
use rable_logic::{VerifiedStreamTransition, verify_pure_stream_transition};
use rable_mir::{RawModuleUnit, pure_stream_transition};

fn proof(text: &str) -> VerifiedStreamTransition {
    let source = pure_stream_transition::lower_project(vec![RawModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_project_module(text).unwrap(),
    }])
    .unwrap();
    verify_pure_stream_transition(&source).unwrap()
}

// A different original proof from the private eight-state fixture: changed
// initial fields, a one-repetition rank, swapped output lanes, and stop byte Y.
// The finite input schedule catalogue is not source-specific.
const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn rank()->u8 ensures{result==0}{let mut i:u8=1;while i>0 invariant{i<=1} decreases{i}{i=i-1;}return i;}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-7,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:17,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let a:[u8;2]=[rank(),0];
    return new Step{next:new State{count,tag:s.tag,small:s.small,medium:s.medium,wide:s.wide,mark:s.mark,top:s.top,flag:!s.flag},report:new Report{lo:hi,hi:lo,used},status:a[0],stop:kind==0&&used==1&&lo==89};
}
"#;

#[test]
fn normal_library_models_distinct_eight_state_ranked_stream_report_without_launch() {
    let p = proof(SOURCE);
    let r = validate_experimental_own_stream_report(&p).unwrap();
    assert!((55..=210).contains(&r.modeled_cases));
    assert_eq!(
        r.modeled_cases,
        r.modeled_complete_cases + r.modeled_write_failure_cases + r.modeled_incomplete_cases
    );
    assert_eq!(
        r.modeled_write_failure_cases,
        r.modeled_zero_progress_cases + r.modeled_write_error_cases
    );
    assert_eq!(
        r.modeled_incomplete_cases,
        r.modeled_incomplete_read_cases + r.modeled_incomplete_write_cases
    );
    assert!(r.modeled_complete_cases > 0);
    assert!(r.modeled_zero_progress_cases > 0 && r.modeled_write_error_cases > 0);
    assert!(r.modeled_incomplete_read_cases > 0 && r.modeled_incomplete_write_cases > 0);
    assert!(r.modeled_nested_calls > 0 && r.modeled_backedges > 0);
    assert!((1..=500_000_000).contains(&r.charged_model_work));
}

#[test]
fn normal_library_refuses_proved_smaller_stream_shape_without_fallback() {
    let p = proof(
        r#"
struct State{count:u8}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16 && kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    return new Step{next:new State{count},report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#,
    );
    assert!(matches!(
        validate_experimental_own_stream_report(&p),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn normal_library_stream_report_retains_distinct_linked_images_for_equal_semantics() {
    use rable_semantics::bounded_multi_line_reference::{ReadOutcome, WriteReply};
    let a = proof(SOURCE);
    let alternative = format!(
        "{}\n{}",
        "#[verified] #[total] fn passthrough(x:u64)->u64 ensures{result==x}{return x;}",
        SOURCE
            .replace(
                "let a:[u8;2]=[rank(),0];",
                "let a:[u8;2]=[rank(),0]; let carried:u64=passthrough(hi);"
            )
            .replace(
                "report:new Report{lo:hi,hi:lo,used}",
                "report:new Report{lo:carried,hi:lo,used}"
            )
    );
    let b = proof(&alternative);
    let detached = proof(SOURCE);
    let aa = compile_experimental_own_stream_report_linked(&a).unwrap();
    let bb = compile_experimental_own_stream_report_linked(&b).unwrap();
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
    assert_eq!(aa.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_eq!(bb.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_ne!(aa.bytes(), bb.bytes());
    let classes = |r: &rable_codegen::OwnO0StreamReportModelReport| {
        [
            r.modeled_cases,
            r.modeled_complete_cases,
            r.modeled_zero_progress_cases,
            r.modeled_write_error_cases,
            r.modeled_incomplete_read_cases,
            r.modeled_incomplete_write_cases,
        ]
    };
    // The full independent gate runs on each actual image, with exact
    // equal source completion classes (not equal instruction count).
    assert_eq!(classes(aa.report()), classes(bb.report()));
    assert!(aa.report().modeled_incomplete_write_cases > 0);
    assert!(aa.report().modeled_incomplete_read_cases > 0);
    // Also compare the independent source observations over shared varied
    // inputs and partial/terminal replies, not merely completion counts.
    for data in [
        &b""[..],
        &b"X\nY\n"[..],
        &b"A\nB\nC"[..],
        &[0, 255, 1, 10][..],
    ] {
        for terminal in [None, Some(ReadOutcome::Eof), Some(ReadOutcome::Error)] {
            let reads = data
                .iter()
                .copied()
                .map(ReadOutcome::Byte)
                .chain(terminal)
                .collect::<Vec<_>>();
            for writes in [
                vec![],
                vec![WriteReply::Progress(1); 512],
                vec![WriteReply::Progress(1)],
                vec![WriteReply::ZeroProgress],
                vec![WriteReply::Error],
            ] {
                assert_eq!(
                    a.interpret(&reads, &writes).unwrap(),
                    b.interpret(&reads, &writes).unwrap()
                );
            }
        }
    }
}

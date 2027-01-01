#![cfg(all(
    feature = "own-o0-line-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, compile_experimental_own_line_stdio_linked, validate_experimental_own_line_stdio,
};
use rable_logic::LineExitProof;
use rable_mir::RawModuleUnit;

fn proof(source: &str) -> LineExitProof {
    let source = rable_mir::pure_line_io::lower_project(vec![RawModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_project_module(source).unwrap(),
    }])
    .unwrap();
    rable_logic::prove_line_exit(rable_logic::verify_pure_line_io(&source).unwrap()).unwrap()
}
const ROOT: &str = r#"
#[verified] fn main()->u64 effects[Io] ensures{result<=255}{
    let mut lo:u64=0;let mut hi:u64=0;let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    return used;
}
"#;

#[test]
fn normal_library_line_models_original_nonfixture_sources_without_launch() {
    let a = proof(&ROOT.replace(
        "return used;",
        "if kind==4 { return 211; } if lo==hi {return 19;} return 73;",
    ));
    let b_src = format!(
        "{}\n{}",
        "#[verified] #[total] fn score(a:u64)->u64 requires{a<=16} ensures{result<=16}{return a;}",
        ROOT.replace("return used;", "return score(used);")
    );
    let b = proof(&b_src);
    let ra = validate_experimental_own_line_stdio(&a).unwrap();
    let rb = validate_experimental_own_line_stdio(&b).unwrap();
    for r in [&ra, &rb] {
        assert_eq!(r.modeled_complete_cases, 1863);
        assert_eq!(r.modeled_incomplete_cases, 2);
        assert_eq!(r.modeled_callback_returns, 3726);
        assert!(r.modeled_instructions > 0);
    }
    assert!(ra.modeled_exit_codes.contains(&211));
    assert_ne!(ra.modeled_exit_codes, rb.modeled_exit_codes);
    assert_eq!(validate_experimental_own_line_stdio(&b).unwrap(), rb);
}

#[test]
fn normal_library_rejects_proved_but_unsupported_aggregate_line_shape() {
    let source = format!(
        "struct Pair {{x:u64,y:u64}}\n{}",
        ROOT.replace(
            "return used;",
            "let pair= new Pair {x:used,y:lo}; return pair.x;"
        )
    );
    let checked = proof(&source);
    assert!(matches!(
        validate_experimental_own_line_stdio(&checked),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn normal_library_retains_distinct_linked_images_for_equal_line_semantics() {
    use rable_semantics::bounded_line_reference::ReadOutcome;
    let a = proof(ROOT);
    let alternative = format!(
        "{}\n{}",
        "#[verified] #[total] fn score(a:u64)->u64 requires{a<=16} ensures{result<=16}{return a;}",
        ROOT.replace("return used;", "return score(used);")
    );
    let b = proof(&alternative);
    let detached = proof(ROOT);
    let aa = compile_experimental_own_line_stdio_linked(&a).unwrap();
    let bb = compile_experimental_own_line_stdio_linked(&b).unwrap();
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
    for input in [
        vec![ReadOutcome::Eof, ReadOutcome::Byte(99)],
        vec![
            ReadOutcome::Byte(0xff),
            ReadOutcome::Byte(0),
            ReadOutcome::Error,
        ],
        [ReadOutcome::Byte(0xff); 17].to_vec(),
    ] {
        let expected = a.source().interpret(&input).unwrap();
        let actual = aa.observe_completed_line(&a, &input).unwrap();
        assert_eq!(
            actual.stream.reads.len(),
            usize::from(expected.observation.attempts)
        );
        assert_eq!(actual.stream.elf.exit_arg, expected.result);
        assert_eq!(actual.calls[1].lo, expected.observation.lo);
        assert_eq!(actual.calls[1].hi, expected.observation.hi);
    }
    assert!(matches!(
        aa.observe_completed_line(&detached, &[ReadOutcome::Eof]),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        aa.observe_completed_line(&a, &[ReadOutcome::Byte(0xff)]),
        Err(OwnO0Error::ModelRejected(_))
    ));
    assert_eq!(aa.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert_eq!(bb.bytes().get(..4), Some(b"\x7fELF".as_slice()));
    assert!(
        aa.bytes() != bb.bytes(),
        "distinct original helper graph must not be a constant byte replacement"
    );
    for report in [aa.report(), bb.report()] {
        assert_eq!(report.modeled_complete_cases, 1863);
        assert_eq!(report.modeled_incomplete_cases, 2);
        assert_eq!(report.modeled_callback_returns, 3726);
    }
    assert_eq!(
        aa.report().modeled_exit_codes,
        bb.report().modeled_exit_codes
    );
    // Compare the original source semantics row for row, not just exit-set
    // equality, then keep the independently validated distinct machine data.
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
            _ => panic!("invalid original row"),
        });
        let first = a.source().interpret(&reads).unwrap();
        let second = b.source().interpret(&reads).unwrap();
        assert_eq!(first.observation, second.observation);
        assert_eq!(first.result, second.result);
        count += 1;
    }
    assert_eq!(count, 1863);
}

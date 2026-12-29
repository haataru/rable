#![cfg(all(
    feature = "own-o0-line-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{OwnO0Error, validate_experimental_own_line_stdio};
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

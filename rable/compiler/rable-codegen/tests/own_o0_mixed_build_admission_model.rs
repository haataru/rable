//! Restricted original MIR Build-admission data, never output authority.
#![cfg(all(
    feature = "own-o0-nominal-mixed-build-admission-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    MixedNominalByValueRoute, OwnO0Error, model_experimental_own_o0_mixed_build_admission,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_unified_mixed_byvalue,
};
use rable_logic::VerifiedProgram;
fn proof(src: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{src}: {:?}", result.findings))
}
fn source(width: usize, array: bool, bool_entry: bool, peer: i16) -> String {
    let padding = width - 6;
    let formals = (0..padding)
        .map(|i| format!(",w{i}:u64"))
        .collect::<String>();
    let args = (0..padding)
        .map(|i| format!(",{}", 51 + i))
        .collect::<String>();
    let (decl, ty, val, contract, project) = if array {
        (
            "",
            "[i16;2]",
            format!("[-1000,{peer}]"),
            "result[0]==old(p)[0] && result[1]==old(p)[1]",
            "q[0]",
        )
    } else {
        (
            "struct Fields{x:i16,y:i16}",
            "Fields",
            format!("new Fields{{x:-1000,y:{peer}}}"),
            "result.x==old(p).x && result.y==old(p).y",
            "q.x",
        )
    };
    let (ret, ensure, value) = if bool_entry {
        ("bool", "result==true", format!("{project} == -1000"))
    } else {
        ("i16", "result==-1000", project.to_owned())
    };
    format!(
        r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
{decl}
#[verified] #[total] fn echo(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->{ret} requires{{true}} ensures{{{ensure}}}{{
 let v:Choice=Choice::Present(true);let p:{ty}={val};let q:{ty}=echo(v{args},p);return {value};
}}
"#
    )
}
#[test]
fn exact_normal_mixed_build_admission_data_matches_fresh_original_source_and_all_tiers() {
    for (width, route) in [
        (6, MixedNominalByValueRoute::Register6),
        (13, MixedNominalByValueRoute::Stack13),
        (32, MixedNominalByValueRoute::Stack32),
    ] {
        for array in [false, true] {
            for bool_entry in [false, true] {
                let src = source(width, array, bool_entry, 43);
                let p = proof(&src);
                let model = model_experimental_own_o0_mixed_build_admission(&p).unwrap();
                let old = model_experimental_own_o0_unified_mixed_byvalue(&p).unwrap();
                let reference = model_experimental_own_o0_nominal_call_source(&p).unwrap();
                let report = model.report();
                let expected = if bool_entry { 1 } else { (-1000i64) as u64 };
                assert_eq!(
                    report.entry_result,
                    if bool_entry {
                        rable_mir::Ty::Bool
                    } else {
                        rable_mir::Ty::I16
                    }
                );
                assert_eq!(report.original_functions, 2);
                assert_eq!(report.original_call_sites, 1);
                assert_eq!(report.original_hidden_result_sites, 1);
                assert_eq!(report.matched.route, route);
                assert_eq!(report.matched.largest_stored_signature_words, width);
                assert_eq!(report.matched.largest_live_mixed_packet_words, width);
                assert_eq!(report.matched.matched.result.words, [expected]);
                assert_eq!(
                    report.matched.matched.calls[0].result.words,
                    [(-1000i64) as u64, 43]
                );
                assert_eq!(report.matched.matched.hidden_store_events, 2);
                assert_eq!(
                    report.matched.matched.stack_word_events,
                    2 * width.saturating_sub(6)
                );
                assert_eq!(&report.matched, old.report());
                assert_eq!(&report.matched.matched.result, reference.source_result());
                assert_eq!(&report.matched.matched.calls, reference.calls());
                model.check_binding(&p).unwrap();
                assert!(matches!(
                    model.check_binding(&proof(&src)),
                    Err(OwnO0Error::BindingRejected(_))
                ));
                let other = proof(&source(width, array, bool_entry, 44));
                let changed = model_experimental_own_o0_mixed_build_admission(&other).unwrap();
                assert_eq!(
                    changed.report().matched.matched.result,
                    report.matched.matched.result
                );
                assert_ne!(
                    changed.report().matched.matched.calls,
                    report.matched.matched.calls
                );
                assert!(model.check_binding(&other).is_err());
            }
        }
    }
}
#[test]
fn exact_normal_mixed_build_admission_data_refuses_entry_graph_and_unsupported_source() {
    let record = source(6, false, false, 43);
    let array = source(14, true, false, 43);
    for (src, error) in [
        (
            record
                .replace(
                    "fn main()->i16 requires{true} ensures{result==-1000}",
                    "fn main() requires{true}",
                )
                .replace("return q.x;", "return;"),
            "Unit stays separate",
        ),
        (
            record.replace(
                "->Fields ensures{",
                "->Fields requires{true && true} ensures{",
            ),
            "literal precondition",
        ),
        (
            record.replace(
                "#[verified] #[total] fn main()",
                "#[verified] #[total] fn unused()->u64{return 1;} #[verified] #[total] fn main()",
            ),
            "graph disconnected",
        ),
        (
            record.replace(
                "requires{true} ensures{result==-1000}",
                "requires{1==1} ensures{result==-1000}",
            ),
            "entry/literal",
        ),
        (
            record.replace("fn main()", "fn main(unused:i16)"),
            "entry/literal",
        ),
        (
            record.replace("result.x==old(p).x && result.y==old(p).y", "result==old(p)"),
            "owned value equality is proof-only",
        ),
    ] {
        let p = proof(&src);
        assert!(
            matches!(model_experimental_own_o0_mixed_build_admission(&p),Err(OwnO0Error::RouteRejected(s)) if s.contains(error)),
            "{src}"
        );
    }
    for src in [
        record.replace("let v:Choice=","let empty:[i16;0]=[];let v:Choice="),
        record.replace("let p:Fields=new Fields{x:-1000,y:43};","let mut p:Fields=new Fields{x:-1000,y:43};p.y=44;"),
        array.replace("return q[0];","let i:u64=0;return q[i];"),
        array.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return q[0];","return read(&q);"),
    ]{
        let p=proof(&src);
        assert!(matches!(model_experimental_own_o0_mixed_build_admission(&p),Err(OwnO0Error::RouteRejected(_))),"{src}");
    }
    let invalid = record.replace("result==-1000", "result==1");
    let mir = rable_mir::lower(&rable_syntax::parse(&invalid).unwrap()).unwrap();
    assert!(rable_logic::verify(&mir).verified.is_none());
}

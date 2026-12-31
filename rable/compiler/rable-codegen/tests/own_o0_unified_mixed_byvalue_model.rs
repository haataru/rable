//! Original mixed nominal/Copy by-value source-selected model-only replay.
#![cfg(all(
    feature = "own-o0-nominal-mixed-unified-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    MixedNominalByValueRoute, OwnO0Error, model_experimental_own_o0_mixed_nominal_byvalue,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_nominal_copy_locals,
    model_experimental_own_o0_unified_mixed_byvalue,
};
use rable_logic::VerifiedProgram;
fn proof(src: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{src}: {:?}", result.findings))
}
fn source(width: usize, array: bool, peer: i16) -> String {
    let singleton = width == 3;
    let sum = width >= 6;
    let minimum = if singleton {
        3
    } else if sum {
        6
    } else {
        4
    };
    let formals = (0..width - minimum)
        .map(|i| format!(",w{i}:u64"))
        .collect::<String>();
    let args = (0..width - minimum)
        .map(|i| format!(",{}", 71 + i))
        .collect::<String>();
    let (choice, value) = if sum {
        (
            "enum Tag {Gone,Number(i16),State(bool)}",
            "Tag::State(true)",
        )
    } else {
        ("enum Tag {Gone,State}", "Tag::State")
    };
    let (decl, ty, val, contract, project) = match (array, singleton) {
        (true, true) => (
            "",
            "[i16;1]",
            "[-1200]".to_owned(),
            "result[0]==old(p)[0]",
            "q[0]",
        ),
        (true, false) => (
            "",
            "[i16;2]",
            format!("[-1200,{peer}]"),
            "result[0]==old(p)[0] && result[1]==old(p)[1]",
            "q[0]",
        ),
        (false, true) => (
            "struct ModelPair{x:i16}",
            "ModelPair",
            "new ModelPair{x:-1200}".to_owned(),
            "result.x==old(p).x",
            "q.x",
        ),
        (false, false) => (
            "struct ModelPair{x:i16,peer:i16}",
            "ModelPair",
            format!("new ModelPair{{x:-1200,peer:{peer}}}"),
            "result.x==old(p).x && result.peer==old(p).peer",
            "q.x",
        ),
    };
    format!(
        r#"
{choice}
{decl}
#[verified] #[total] fn receive(v:Tag{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->i16 ensures{{result==-1200}}{{
 let v:Tag={value};let p:{ty}={val};let q:{ty}=receive(v{args},p);return {project};
}}
"#
    )
}

#[test]
fn exact_normal_unified_mixed_record_array_tiers_alternate_source_and_old_narrow_isolation() {
    for width in [3usize, 4, 5, 6, 7, 9, 13, 14, 32] {
        let route = match width {
            3..=6 => MixedNominalByValueRoute::Register6,
            7..=13 => MixedNominalByValueRoute::Stack13,
            _ => MixedNominalByValueRoute::Stack32,
        };
        for array in [false, true] {
            let src = source(width, array, 43);
            let p = proof(&src);
            let model = model_experimental_own_o0_unified_mixed_byvalue(&p).unwrap();
            let original = model_experimental_own_o0_nominal_call_source(&p).unwrap();
            let report = model.report();
            assert_eq!(report.route, route);
            assert_eq!(report.largest_stored_signature_words, width);
            assert_eq!(report.largest_live_mixed_packet_words, width);
            assert_eq!(&report.matched.result, original.source_result());
            assert_eq!(&report.matched.calls, original.calls());
            let full = (-1200i64) as u64;
            let words = if width == 3 {
                vec![full]
            } else {
                vec![full, 43]
            };
            assert_eq!(report.matched.result.words, [full]);
            assert_eq!(
                report.matched.calls[0].arguments[0].words,
                if width >= 6 { vec![2, 0, 1] } else { vec![1] }
            );
            assert_eq!(
                report.matched.calls[0].arguments.last().unwrap().words,
                words
            );
            assert_eq!(report.matched.calls[0].result.words, words);
            assert_eq!(report.matched.hidden_store_events, words.len());
            assert_eq!(
                report.matched.stack_word_events,
                2 * width.saturating_sub(6)
            );
            model.check_binding(&p).unwrap();
            assert!(matches!(
                model.check_binding(&proof(&src)),
                Err(OwnO0Error::BindingRejected(_))
            ));
            if width > 3 {
                let other = proof(&source(width, array, 44));
                let changed = model_experimental_own_o0_unified_mixed_byvalue(&other).unwrap();
                assert_eq!(changed.report().matched.result, report.matched.result);
                assert_ne!(changed.report().matched.calls, report.matched.calls);
                assert!(model.check_binding(&other).is_err());
            }
            if (7..=13).contains(&width) {
                let old = model_experimental_own_o0_mixed_nominal_byvalue(&p).unwrap();
                assert_eq!(&report.matched, old.report());
                old.check_binding(&p).unwrap();
            } else {
                assert!(model_experimental_own_o0_mixed_nominal_byvalue(&p).is_err());
            }
            assert!(model_experimental_own_o0_nominal_copy_locals(&p).is_err());
        }
    }
}
#[test]
fn exact_normal_unified_mixed_rejects_dead_only_unsupported_source_and_limit() {
    let record = source(7, false, 43);
    let array = source(14, true, 43);
    for src in [
        record.replace("let v:Tag=","let empty:[i16;0]=[];let v:Tag="),
        record.replace("let p:ModelPair=new ModelPair{x:-1200,peer:43};","let mut p:ModelPair=new ModelPair{x:-1200,peer:43};p.peer=44;"),
        array.replace("return q[0];","let i:u64=0;return q[i];"),
        array.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return q[0];","return read(&q);"),
        record.replace("result.x==old(p).x && result.peer==old(p).peer","result==old(p)"),
    ]{
        let p=proof(&src);
        assert!(matches!(model_experimental_own_o0_unified_mixed_byvalue(&p),Err(OwnO0Error::RouteRejected(_))),"{src}");
    }
    let wide = source(32, false, 43);
    let unused = wide
        .lines()
        .find(|s| s.contains("fn receive("))
        .unwrap()
        .replace("fn receive(", "fn unused(");
    let dead = record.replace(
        "#[verified] #[total] fn main()",
        &format!("{unused} #[verified] #[total] fn main()"),
    );
    let p = proof(&dead);
    assert!(
        matches!(model_experimental_own_o0_unified_mixed_byvalue(&p),Err(OwnO0Error::RouteRejected(s)) if s.contains("requires live mixed aggregate-return Stack32"))
    );
    let invalid = source(33, true, 43);
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&invalid).unwrap()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("exceeds 32 flattened ABI words"))
    );
}

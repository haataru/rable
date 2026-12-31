//! Opt-in model-only original nominal + fixed by-value aggregate Stack13.
#![cfg(all(
    feature = "own-o0-nominal-mixed-byvalue-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, model_experimental_own_o0_mixed_nominal_byvalue,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_nominal_copy_locals,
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
    let formals = (0..width - 6)
        .map(|i| format!(",w{i}:u64"))
        .collect::<String>();
    let args = (0..width - 6)
        .map(|i| format!(",{}", 22 + i))
        .collect::<String>();
    let (decl, ty, val, contract, project) = if array {
        (
            "",
            "[i16;2]",
            format!("[-1234,{peer}]"),
            "result[0]==old(p)[0] && result[1]==old(p)[1]",
            "q[0]",
        )
    } else {
        (
            "struct Pair{a:i16,b:i16}",
            "Pair",
            format!("new Pair{{a:-1234,b:{peer}}}"),
            "result.a==old(p).a && result.b==old(p).b",
            "q.a",
        )
    };
    format!(
        r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
{decl}
#[verified] #[total] fn transport(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->i16 ensures{{result==-1234}}{{
 let v:Choice=Choice::Present(true);let p:{ty}={val};let q:{ty}=transport(v{args},p);return {project};
}}
"#
    )
}
#[test]
fn exact_normal_mixed_stack13_source_bound_alternate_values_and_replay() {
    for (width, array) in [(7, false), (9, true), (13, false), (13, true)] {
        let src = source(width, array, 57);
        let p = proof(&src);
        let model = model_experimental_own_o0_mixed_nominal_byvalue(&p).unwrap();
        let original = model_experimental_own_o0_nominal_call_source(&p).unwrap();
        let report = model.report();
        assert_eq!(&report.result, original.source_result());
        assert_eq!(&report.calls, original.calls());
        assert_eq!(report.result.words, [(-1234i64) as u64]);
        assert_eq!(report.calls[0].arguments[0].words, [2, 0, 1]);
        assert_eq!(
            report.calls[0].arguments.last().unwrap().words,
            [(-1234i64) as u64, 57]
        );
        assert_eq!(report.calls[0].result.words, [(-1234i64) as u64, 57]);
        assert_eq!(report.stack_word_events, 2 * (width - 6));
        assert_eq!(report.hidden_store_events, 2);
        model.check_binding(&p).unwrap();
        assert!(matches!(
            model.check_binding(&proof(&src)),
            Err(OwnO0Error::BindingRejected(_))
        ));
        let other = proof(&source(width, array, 58));
        let changed = model_experimental_own_o0_mixed_nominal_byvalue(&other).unwrap();
        assert_eq!(changed.report().result, report.result);
        assert_ne!(changed.report().calls, report.calls);
        assert!(model.check_binding(&other).is_err());
        assert!(model_experimental_own_o0_nominal_copy_locals(&p).is_err());
    }
}

#[test]
fn exact_normal_mixed_refuses_unadmitted_original_shapes_and_whole_value_eq() {
    let record = source(7, false, 57);
    let array = source(13, true, 57);
    for src in [
        source(6,false,57),
        record.replace("let v:Choice=","let empty:[i16;0]=[];let v:Choice="),
        record.replace("let p:Pair=new Pair{a:-1234,b:57};", "let mut p:Pair=new Pair{a:-1234,b:57};p.b=58;"),
        array.replace("return q[0];","let i:u64=0;return q[i];"),
        array.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return q[0];","return read(&q);"),
        source(14,true,57),
    ] {
        let p=proof(&src);
        assert!(matches!(model_experimental_own_o0_mixed_nominal_byvalue(&p),Err(OwnO0Error::RouteRejected(_))),"{src}");
    }
    for src in [
        record.replace("result.a==old(p).a && result.b==old(p).b","result==old(p)"),
        record.replace("result.a==old(p).a && result.b==old(p).b","result.a==old(p).a && (true && result==old(p))"),
        record.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn unused(a:Pair)->Pair ensures{true && result==old(a)}{return a;} #[verified] #[total] fn main()"),
    ] {
        let p=proof(&src);
        assert!(matches!(model_experimental_own_o0_mixed_nominal_byvalue(&p),Err(OwnO0Error::RouteRejected(s)) if s.contains("owned value equality is proof-only")));
    }
    let invalid = array.replace(
        "result[0]==old(p)[0] && result[1]==old(p)[1]",
        "result==old(p)",
    );
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&invalid).unwrap()).unwrap_err();
    assert!(diagnostics.iter().any(|d| {
        d.message
            .contains("Eq cannot compare or compute values of type Array")
    }));
}

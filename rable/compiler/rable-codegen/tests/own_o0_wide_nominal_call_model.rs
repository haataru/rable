//! Explicit wide nominal model data; original narrow route remains separate.
#![cfg(all(
    feature = "own-o0-nominal-call-wide-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, model_experimental_own_o0_nominal_call,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_wide_nominal_call,
};
use rable_logic::VerifiedProgram;

fn source(width: usize, signed: i16, first: u64) -> String {
    let extra_formals = (0..width - 10)
        .map(|i| format!(",p{i}:u64"))
        .collect::<String>();
    let extra_values = (0..width - 10)
        .map(|i| format!(",{}", first + i as u64))
        .collect::<String>();
    format!(
        r#"
enum M {{ Empty, Signed(i16), Flag(bool) }}
enum N {{ Empty, Signed(i16), Flag(bool) }}
#[verified] #[total] fn echo(a:M,b:N{extra_formals},last:M)->M ensures{{result==old(last)}}{{return last;}}
#[verified] #[total] fn main()->i16 ensures{{result=={signed}}}{{
    let h:M=M::Flag(false);let p:N=N::Flag(true);let t:M=M::Signed({signed});
    let v:M=echo(h,p{extra_values},t);
    match v {{ M::Signed(x) => {{return x;}}, M::Empty => {{return 0;}}, M::Flag(b) => {{return 1;}} }}
}}
"#
    )
}
fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{source}: {:?}", result.findings))
}
#[test]
fn exact_normal_wide_nominal_14_32_same_image_source_and_full_returns() {
    for (width, signed) in [(14, -32768i16), (32, -12345i16)] {
        let src = source(width, signed, 100);
        let p = proof(&src);
        let model = model_experimental_own_o0_wide_nominal_call(&p).unwrap();
        let report = model.report();
        let matched = &report.matched;
        let independent = model_experimental_own_o0_nominal_call_source(&p).unwrap();
        assert_eq!(&matched.result, independent.source_result());
        assert_eq!(&matched.calls, independent.calls());
        assert_eq!(matched.result.words, [signed as i64 as u64]);
        assert_eq!(matched.calls[0].arguments[0].words, [2, 0, 0]);
        assert_eq!(matched.calls[0].arguments[1].words, [2, 0, 1]);
        assert_ne!(
            matched.calls[0].arguments[0].ty,
            matched.calls[0].arguments[1].ty
        );
        assert_eq!(
            matched.calls[0].arguments.last().unwrap().words,
            [1, signed as i64 as u64, 0]
        );
        assert_eq!(matched.calls[0].result.words, [1, signed as i64 as u64, 0]);
        assert_eq!(matched.stack_word_events, (width - 6) * 2);
        assert_eq!(matched.hidden_store_events, 3);
        assert_eq!(report.wide_nominal_calls, 1);
        assert_eq!(report.largest_nominal_packet_words, width);
        assert!(matched.machine_events > matched.calls.len());
        model.check_binding(&p).unwrap();
        assert!(matches!(
            model.check_binding(&proof(&src)),
            Err(OwnO0Error::BindingRejected(_))
        ));
        let other = proof(&source(width, signed, 900));
        let changed = model_experimental_own_o0_wide_nominal_call(&other).unwrap();
        assert_eq!(changed.report().matched.result, matched.result);
        assert_ne!(changed.report().matched.calls, matched.calls);
        assert!(matches!(
            model.check_binding(&other),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(model_experimental_own_o0_nominal_call(&p).is_err());
    }
}

#[test]
fn exact_normal_wide_nominal_rejects_narrow_dead_only_aggregate_and_33() {
    let narrow = proof(&source(13, -12345, 100));
    assert!(model_experimental_own_o0_nominal_call(&narrow).is_ok());
    assert!(matches!(
        model_experimental_own_o0_wide_nominal_call(&narrow),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let dead=source(14,-12345,100)
        .replace("#[verified] #[total] fn main()", "#[verified] #[total] fn small(x:M)->M ensures{result==old(x)}{return x;} #[verified] #[total] fn main()")
        .replace("let v:M=echo(h,p,100,101,102,103,t);", "if false {let unused:M=echo(h,p,100,101,102,103,t);} let v:M=small(t);");
    let dead = proof(&dead);
    let source_only = model_experimental_own_o0_nominal_call_source(&dead).unwrap();
    assert_eq!(source_only.calls().len(), 1);
    assert!(matches!(
        model_experimental_own_o0_wide_nominal_call(&dead),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let aggregate = source(14, -12345, 100)
        .replace("enum M {", "struct Pair{x:u16} enum M {")
        .replace("let h:M=", "let record:Pair=new Pair{x:7};let h:M=");
    let aggregate = proof(&aggregate);
    assert!(matches!(
        model_experimental_own_o0_wide_nominal_call(&aggregate),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let src = source(33, -12345, 100);
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&src).unwrap()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("exceeds 32 flattened ABI words")),
        "{diagnostics:?}"
    );
}

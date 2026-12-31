//! Normal nominal-call model-only API; never launch emitted ELF.
#![cfg(all(
    feature = "own-o0-nominal-call-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0Route, compile_experimental_own_o0, model_experimental_own_o0_fixed_copy,
    model_experimental_own_o0_nominal_call, model_experimental_own_o0_nominal_call_source,
};
use rable_logic::VerifiedProgram;
fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{source}: {:?}", result.findings))
}
const SOURCE: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
enum N { Empty, Signed(i16), Flag(bool) }
enum Color { Red, Blue }
#[verified] #[total] fn echo(a:M,b:N,c:u64,d:Color)->M {return a;}
#[verified] #[total] fn color(c:Color)->Color{return c;}
#[verified] #[total] fn main()->u8 ensures{result==42}{
 let a:M=M::Signed(-32768);let b:N=N::Flag(true);let c:Color=Color::Blue;
 let a2:M=echo(a,b,0,c);let c2:Color=color(c);return 42;
}
"#;

#[test]
fn exact_normal_nominal_call_model_matches_nine_word_abi_and_replays() {
    let p = proof(SOURCE);
    let detached = proof(SOURCE);
    let other = proof(&SOURCE.replace("Color::Blue;", "Color::Red;"));
    let m = model_experimental_own_o0_nominal_call(&p).unwrap();
    let r = m.report();
    let independent = model_experimental_own_o0_nominal_call_source(&p).unwrap();
    assert_eq!(&r.calls, independent.calls());
    assert_eq!(&r.result, independent.source_result());
    assert_eq!(r.result.words, [42]);
    assert_eq!(r.calls[0].arguments[0].words, [1, (-32768i64) as u64, 0]);
    assert_eq!(r.calls[0].arguments[1].words, [2, 0, 1]);
    assert_eq!(r.calls[0].result.words, [1, (-32768i64) as u64, 0]);
    assert_eq!(r.calls[1].result.words, [1]);
    assert_ne!(r.calls[0].arguments[0].ty, r.calls[0].arguments[1].ty);
    assert_eq!(r.stack_word_events, 6);
    assert_eq!(r.hidden_store_events, 3);
    assert!(r.machine_events > r.calls.len());
    assert!(matches!(
        m.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        m.check_binding(&other),
        Err(OwnO0Error::BindingRejected(_))
    ));
    m.check_binding(&p).unwrap();
    let changed = model_experimental_own_o0_nominal_call(&other).unwrap();
    assert_eq!(changed.report().result, r.result);
    assert_ne!(changed.report().calls, r.calls);
    assert!(model_experimental_own_o0_fixed_copy(&p).is_err());
    assert!(compile_experimental_own_o0(&p, OwnO0Route::NominalSumCopy).is_err());
}

#[test]
fn exact_normal_nominal_call_model_evaluates_return_and_bounds_packet() {
    let src=SOURCE.replace("->M {return a;}", "->M ensures{result==old(a)} {return a;}")
        .replace("fn main()->u8 ensures{result==42}","fn main()->i16 ensures{result==-32768}")
        .replace("let c2:Color=color(c);return 42;", "let c2:Color=color(c);match a2 { M::Signed(v) => {return v;}, M::Empty => {return 0;}, M::Flag(b) => {return 1;} }");
    let wide = src
        .replace("d:Color)", "d:Color,e:u64,f:u64,g:u64,h:u64)")
        .replace("echo(a,b,0,c)", "echo(a,b,0,c,7,8,9,10)");
    let p = proof(&wide);
    let m = model_experimental_own_o0_nominal_call(&p).unwrap();
    assert_eq!(m.report().result.words, [(-32768i64) as u64]);
    assert_eq!(m.report().stack_word_events, 14);
    assert_eq!(m.report().hidden_store_events, 3);
    m.check_binding(&p).unwrap();
    let wide2 = wide.replace("-32768", "-12345");
    let p2 = proof(&wide2);
    assert_eq!(
        model_experimental_own_o0_nominal_call(&p2)
            .unwrap()
            .report()
            .result
            .words,
        [(-12345i64) as u64]
    );
    let too_wide = wide
        .replace("h:u64)", "h:u64,j:u64)")
        .replace("0,c,7,8,9,10)", "0,c,7,8,9,10,11)");
    let rejected = proof(&too_wide);
    assert!(model_experimental_own_o0_nominal_call(&rejected).is_err());
    let aggregate_local = SOURCE
        .replace("enum M {", "struct Pair{x:u16} enum M {")
        .replace("let a:M=", "let p:Pair=new Pair{x:7};let a:M=");
    let rejected = proof(&aggregate_local);
    assert!(matches!(
        model_experimental_own_o0_nominal_call(&rejected),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

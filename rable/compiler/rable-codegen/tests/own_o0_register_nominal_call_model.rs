//! Lightweight pure nominal no-stack normal model, no wide/Copy features required.
#![cfg(all(
    feature = "own-o0-nominal-register-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, model_experimental_own_o0_nominal_call,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_register_nominal_call,
};
use rable_logic::VerifiedProgram;
const SOURCE: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
enum Color { Red, Blue }
#[verified] #[total] fn echo(a:M,b:u64,c:Color)->M ensures{result==old(a)}{return a;}
#[verified] #[total] fn color(c:Color)->Color{return c;}
#[verified] #[total] fn main()->i16 ensures{result==-12345}{
 let a:M=M::Signed(-12345);let c:Color=Color::Blue;
 let r:M=echo(a,0,c);let c2:Color=color(c);
 match r { M::Signed(x)=>{return x;}, M::Empty=>{return 0;}, M::Flag(b)=>{return 1;} }
}
"#;
fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{source}: {:?}", result.findings))
}
#[test]
fn exact_normal_pure_register_nominal_source_full_result_and_zero_stack() {
    let p = proof(SOURCE);
    let model = model_experimental_own_o0_register_nominal_call(&p).unwrap();
    let report = model.report();
    let original = model_experimental_own_o0_nominal_call_source(&p).unwrap();
    assert_eq!(&report.result, original.source_result());
    assert_eq!(&report.calls, original.calls());
    assert_eq!(report.result.words, [(-12345i64) as u64]);
    assert_eq!(report.calls[0].result.words, [1, (-12345i64) as u64, 0]);
    assert_eq!(report.calls[0].arguments[2].words, [1]);
    assert_eq!(report.stack_word_events, 0);
    assert_eq!(report.hidden_store_events, 3);
    model.check_binding(&p).unwrap();
    let other = proof(&SOURCE.replace("Color::Blue;", "Color::Red;"));
    let changed = model_experimental_own_o0_register_nominal_call(&other).unwrap();
    assert_eq!(changed.report().result, report.result);
    assert_ne!(changed.report().calls, report.calls);
    assert!(matches!(
        model.check_binding(&proof(SOURCE)),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        model.check_binding(&other),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(model_experimental_own_o0_nominal_call(&p).is_err());
    let p = proof(
        "enum C{Red,Blue} #[verified] #[total] fn c()->C ensures{result==C::Blue}{return C::Blue;} #[verified] #[total] fn main()->u8 ensures{result==42}{let x:C=c();if x==C::Blue{return 42;}return 0;}",
    );
    let m = model_experimental_own_o0_register_nominal_call(&p).unwrap();
    assert_eq!(m.report().result.words, [42]);
    assert_eq!(m.report().stack_word_events, 0);
    assert_eq!(m.report().hidden_store_events, 0);
    m.check_binding(&p).unwrap();
}
#[test]
fn exact_normal_pure_register_nominal_rejects_stack_and_copy_locals() {
    for src in [
        SOURCE
            .replace("c:Color)->M", "c:Color,p:u64)->M")
            .replace("echo(a,0,c)", "echo(a,0,c,7)"),
        SOURCE
            .replace("enum M {", "struct P{x:u8} enum M {")
            .replace("let a:M=", "let q:P=new P{x:7};let a:M="),
    ] {
        let p = proof(&src);
        assert!(matches!(
            model_experimental_own_o0_register_nominal_call(&p),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

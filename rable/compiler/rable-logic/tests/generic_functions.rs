use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{Program, Statement, Ty, lower};

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn check(src: &str) -> Report {
    verify(&mir(src))
}
fn good(src: &str) {
    let r = check(src);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
}
const IDENTITY: &str =
    "#[verified] #[total] fn identity<T>(x:T)->T ensures{result==old(x)}{return x;}";
fn identity(src: &str) -> String {
    format!("{IDENTITY}\n{src}")
}

#[test]
fn signed_unsigned_and_bool_instances_have_distinct_own_proofs() {
    let p = mir(&identity(
        "fn main()->i16 ensures{result==(-7)}{let a:i8=identity::<i8>(-7);let b:u8=identity::<u8>(255);let c:bool=identity::<bool>(true);if c && b==255{return cast::<i16>(a);}else{return 0;}}",
    ));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let mut tys = Vec::new();
    for f in &p.functions {
        if f.name.starts_with("__rable_mono_fn_") {
            assert_eq!(f.params.len(), 1);
            assert_eq!(f.locals[f.params[0]].ty, f.ret);
            assert!(r.findings.iter().any(|finding|finding.function==f.name&&finding.verdict==Verdict::Proved));
            tys.push(f.ret.clone());
        }
    }
    assert_eq!(tys.len(), 3);
    assert!(tys.contains(&Ty::I8) && tys.contains(&Ty::U8) && tys.contains(&Ty::Bool));
    assert!(!p.functions.iter().any(|f| f.name == "identity"));
}
#[test]
fn all_scalar_type_instances_are_exact() {
    let cases = [
        ("i8", "-128"),
        ("i16", "-32768"),
        ("i32", "-2147483648"),
        ("i64", "-9223372036854775808"),
        ("u8", "255"),
        ("u16", "65535"),
        ("u32", "4294967295"),
        ("u64", "18446744073709551615"),
        ("bool", "true"),
    ];
    let mut src = IDENTITY.to_owned();
    for (ty, lit) in cases {
        src += &format!(
            " fn call_{ty}()->{ty} ensures{{result=={lit}}} {{return identity::<{ty}>({lit});}}"
        );
    }
    good(&src);
}
#[test]
fn generic_calls_inside_instances_preserve_closed_dependency_order() {
    let src = identity(
        "#[total] fn chain<T>(x:T)->T ensures{result==x}{return identity::<T>(x);} #[total] fn chain2<T>(x:T)->T ensures{result==x}{return chain::<T>(x);} fn f(a:u16)->u16 ensures{result==a}{return chain2::<u16>(a);}",
    );
    let p = mir(&src);
    let (r, trace) = rable_logic::verify_with_trace(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let first = trace.first().unwrap().function.clone();
    assert!(first.contains("identity"), "{first}");
    assert!(certify_linear(&p).is_ok());
}
#[test]
fn concrete_generic_record_result_and_swapped_pair_proofs() {
    good(
        "struct Box<T>{value:T} #[total] fn make<T>(x:T)->Box<T> ensures{result.value==old(x)}{return new Box<T>{value:x};} fn f(a:u16)->u16 ensures{result==a}{return make::<u16>(a).value;}",
    );
    good(
        "struct Pair<A,B>{left:A,right:B} #[total] fn swap<A,B>(p:Pair<A,B>)->Pair<B,A> ensures{result.left==old(p).right && result.right==old(p).left}{return new Pair<B,A>{left:p.right,right:p.left};} fn f(a:Pair<i8,bool>)->i8 ensures{result==a.left}{return swap::<i8,bool>(a).right;}",
    );
}
#[test]
fn one_good_and_one_failing_instance_never_yield_a_whole_program_token() {
    // x+x is 200, which fits u8 but not i8. Both templates are syntactically
    // valid and both calls meet requires. Verify each concrete instance,
    // never assume a proof for one width covers the other.
    let src = "#[total] fn double<T>(x:T)->T requires{x==100} ensures{result>x}{return x+x;} fn good()->u8{return double::<u8>(100);} fn bad()->i8{return double::<i8>(100);}";
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_none());
    let good = p
        .functions
        .iter()
        .find(|f| f.name.contains("double") && f.ret == Ty::U8)
        .unwrap();
    let bad = p
        .functions
        .iter()
        .find(|f| f.name.contains("double") && f.ret == Ty::I8)
        .unwrap();
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == good.name && f.verdict == Verdict::Proved)
    );
    assert!(
        r.findings.iter().any(|f| f.function == bad.name
            && f.verdict == Verdict::Refuted
            && f.counterexample == [("x".into(), "100".into())]),
        "{:?}",
        r.findings
    );
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "bad" && f.obligation.contains("was not admitted"))
    );
    assert!(certify_linear(&p).is_err());
}
#[test]
fn replay_uses_instantiated_parameter_types_in_false_contract() {
    let src = "#[total] fn wrong<T>(x:T)->T ensures{result!=x}{return x;} fn f(x:bool)->bool{return wrong::<bool>(x);}";
    let r = check(src);
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.function.contains("wrong") && f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(f.counterexample.len(), 1);
    assert_eq!(f.counterexample[0].0, "x");
    assert!(matches!(f.counterexample[0].1.as_str(), "true" | "false"));
}
#[test]
fn malformed_concrete_call_cannot_cross_instance_type_boundaries() {
    let mut p = mir(&identity(
        "fn f(a:i8,b:u8)->i8{let y:u8=identity::<u8>(b);return identity::<i8>(a);}",
    ));
    let unsigned = p
        .functions
        .iter()
        .find(|f| f.name.contains("identity") && f.ret == Ty::U8)
        .unwrap()
        .name
        .clone();
    let caller = p.functions.iter_mut().find(|f| f.name == "f").unwrap();
    let mut changed = false;
    for block in &mut caller.blocks {
        for stmt in &mut block.statements {
            if let Statement::Call { function, dest, .. } = stmt
                && caller.locals[*dest].ty == Ty::I8
            {
                *function = unsigned.clone();
                changed = true;
            }
        }
    }
    assert!(changed);
    assert!(verify(&p).verified.is_none());
}
#[test]
fn uninstantiated_generic_template_is_not_an_executable_theorem() {
    let p = mir(
        "#[total] fn unused<T>(x:T)->T ensures{false}{return x;} fn main()->i8 ensures{result==1}{return 1;}",
    );
    assert!(!p.functions.iter().any(|f| f.name.contains("unused")));
    assert!(verify(&p).verified.is_some());
    // Upon use, the false contract is instantiated and must be proved.
    let r = check(
        "#[total] fn unused<T>(x:T)->T ensures{false}{return x;} fn main()->i8{return unused::<i8>(1);}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function.contains("unused") && f.verdict == Verdict::Refuted)
    );
}

#[test]
fn contracts_on_aggregate_specializations_use_the_concrete_record_fields() {
    let source = "
        struct Packet {marker:u8}
        #[total] fn project<T>(p:T)->u8 ensures{result==old(p).marker}{return p.marker;}
        fn use_it(p:Packet)->u8 ensures{result==old(p).marker}{return project::<Packet>(p);}";
    good(source);
    let r = check(&source.replace("return p.marker;", "return 0;"));
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(
            |f| f.function.starts_with("__rable_mono_fn_agg_") && f.verdict == Verdict::Refuted
        ),
        "{:?}",
        r.findings
    );
}

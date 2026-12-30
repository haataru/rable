//! Explicit source-selected register/stack mixed local model data only.
#![cfg(all(
    feature = "own-o0-nominal-copy-locals-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    NominalCopyPacketProfile, OwnO0Error, model_experimental_own_o0_nominal_call,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_nominal_copy_locals,
    model_experimental_own_o0_wide_nominal_call,
};
use rable_logic::VerifiedProgram;
use rable_mir::Ty;

fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{source}: {:?}", result.findings))
}
fn mixed(width: usize, peer: i16) -> String {
    let formals = (0..width - 5)
        .map(|i| format!(",p{i}:u64"))
        .collect::<String>();
    let values = (0..width - 5)
        .map(|i| format!(",{}", 7 + i))
        .collect::<String>();
    format!(
        r#"
enum M {{ Empty, Signed(i16), Flag(bool) }}
struct Pair {{x:i16,peer:i16}}
#[verified] #[total] fn echo(seed:i16,v:M{formals})->M ensures{{result==M::Signed(seed)}}{{
    let r:Pair=new Pair{{x:seed,peer:19}};let mut q:Pair=r;q=q;
    let a:[i16;2]=[q.x,q.peer];let b:[i16;2]=a;
    let y:i16=b[0];return M::Signed(y);
}}
#[verified] #[total] fn main()->i16 ensures{{result==-32768}}{{
    let p:Pair=new Pair{{x:-32768,peer:{peer}}};let n:i16=p.x;
    let s:M=M::Flag(true);let r:M=echo(n,s{values});
    match r {{ M::Signed(x)=>{{return x;}}, M::Empty=>{{return 0;}}, M::Flag(b)=>{{return 1;}} }}
}}
"#
    )
}
fn wide(peer: i16) -> String {
    let formals = (0..22).map(|i| format!(",p{i}:u64")).collect::<String>();
    let values = (0..22).map(|i| format!(",{}", 100 + i)).collect::<String>();
    format!(
        r#"
enum M {{ Empty, Signed(i16), Flag(bool) }}
enum N {{ Empty, Signed(i16), Flag(bool) }}
struct Pair {{x:i16,peer:i16}}
#[verified] #[total] fn echo(a:M,b:N{formals},last:M)->M ensures{{result==old(last)}}{{return last;}}
#[verified] #[total] fn main()->i16 ensures{{result==-12345}}{{
    let h:M=M::Flag(false);let p:N=N::Flag(true);
    let p2:Pair=new Pair{{x:-12345,peer:{peer}}};let a:[i16;2]=[p2.x,p2.peer];let b:[i16;2]=a;
    let y:i16=b[0];let t:M=M::Signed(y);let v:M=echo(h,p{values},t);
    match v {{ M::Signed(x)=>{{return x;}}, M::Empty=>{{return 0;}}, M::Flag(b)=>{{return 1;}} }}
}}
"#
    )
}

#[test]
fn exact_normal_nominal_copy_local_register_stack13_stack32_original_assignments() {
    for (width, profile, signed, src, other) in [
        (
            5,
            NominalCopyPacketProfile::Register6,
            -32768i16,
            mixed(5, 7),
            mixed(5, 8),
        ),
        (
            9,
            NominalCopyPacketProfile::Stack13,
            -32768,
            mixed(9, 7),
            mixed(9, 8),
        ),
        (
            32,
            NominalCopyPacketProfile::Stack32,
            -12345,
            wide(7),
            wide(8),
        ),
    ] {
        let p = proof(&src);
        let model = model_experimental_own_o0_nominal_copy_locals(&p).unwrap();
        let report = model.report();
        assert_eq!(report.profile, profile);
        assert_eq!(report.largest_stored_signature_words, width);
        assert_eq!(report.largest_live_nominal_packet_words, width);
        let independent = model_experimental_own_o0_nominal_call_source(&p).unwrap();
        assert_eq!(&report.matched.result, independent.source_result());
        assert_eq!(&report.matched.calls, independent.calls());
        assert_eq!(report.matched.result.words, [signed as i64 as u64]);
        assert_eq!(
            report.matched.calls[0].result.words,
            [1, signed as i64 as u64, 0]
        );
        assert_eq!(
            report.matched.stack_word_events,
            width.saturating_sub(6) * 2
        );
        assert_eq!(report.matched.hidden_store_events, 3);
        assert!(report.local_assignments.iter().any(
            |a| matches!(&a.source_value.ty,Ty::Record{name,..} if name=="Pair")
                && a.source_value.words == [signed as i64 as u64, 7]
        ));
        assert!(
            report
                .local_assignments
                .iter()
                .any(|a| matches!(a.source_value.ty, Ty::Array(..)))
        );
        model.check_binding(&p).unwrap();
        let p2 = proof(&other);
        let changed = model_experimental_own_o0_nominal_copy_locals(&p2).unwrap();
        assert_eq!(changed.report().matched.result, report.matched.result);
        assert_ne!(changed.report().local_assignments, report.local_assignments);
        assert!(matches!(
            model.check_binding(&p2),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(matches!(
            model.check_binding(&proof(&src)),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(model_experimental_own_o0_nominal_call(&p).is_err());
        assert!(model_experimental_own_o0_wide_nominal_call(&p).is_err());
    }
    // A real zero-argument unit-enum result is still a live nominal
    // register-only boundary; no hidden pointer or stack word is invented.
    let p = proof(
        r#"
enum Color{Red,Blue}
struct Pair{x:u8,y:u8}
#[verified] #[total] fn color()->Color ensures{result==Color::Blue}{return Color::Blue;}
#[verified] #[total] fn main()->u8 ensures{result==42}{
 let p:Pair=new Pair{x:42,y:7};let c:Color=color();
 if c==Color::Blue{return p.x;} return p.y;
}
"#,
    );
    let m = model_experimental_own_o0_nominal_copy_locals(&p).unwrap();
    assert_eq!(m.report().profile, NominalCopyPacketProfile::Register6);
    assert_eq!(m.report().largest_stored_signature_words, 0);
    assert_eq!(m.report().largest_live_nominal_packet_words, 0);
    assert_eq!(m.report().matched.result.words, [42]);
    assert_eq!(m.report().matched.hidden_store_events, 0);
    assert_eq!(m.report().matched.stack_word_events, 0);
    m.check_binding(&p).unwrap();
}

#[test]
fn exact_normal_nominal_copy_local_rejects_dead_wide_dynamic_partial_empty_and_aggregate_abi() {
    let base = mixed(5, 7);
    let dead=base.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn dead(a:M,p0:u64,p1:u64,p2:u64,p3:u64,p4:u64,p5:u64,p6:u64,p7:u64,p8:u64,p9:u64)->M ensures{result==old(a)}{return a;} #[verified] #[total] fn main()")
        .replace("let r:M=echo(n,s);","if false{let unused:M=dead(s,0,1,2,3,4,5,6,7,8,9);} let r:M=echo(n,s);");
    let p = proof(&dead);
    let source = model_experimental_own_o0_nominal_call_source(&p).unwrap();
    assert_eq!(source.calls().len(), 1);
    assert!(matches!(
        model_experimental_own_o0_nominal_copy_locals(&p),
        Err(OwnO0Error::RouteRejected(_))
    ));
    for src in [
        base.replace("let y:i16=b[0];","let i:u64=0;let y:i16=b[i];"),
        base.replace("q=q;","q=q;q.peer=19;"),
        base.replace("let p:Pair=", "let empty:[i16;0]=[];let p:Pair="),
        base.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn take(p:Pair)->i16 ensures{result==p.x}{return p.x;} #[verified] #[total] fn main()").replace("let n:i16=p.x;","let n:i16=take(p);")
    ]{
        let p=proof(&src);
        assert!(matches!(model_experimental_own_o0_nominal_copy_locals(&p),Err(OwnO0Error::RouteRejected(_))),"{src}");
    }
    let no_copy = proof(
        "enum M{None,Some(i16)} #[verified] #[total] fn echo(m:M)->M ensures{result==old(m)}{return m;} #[verified] #[total] fn main()->u8 ensures{result==42}{let x:M=M::Some(-1);let y:M=echo(x);return 42;}",
    );
    assert!(matches!(
        model_experimental_own_o0_nominal_copy_locals(&no_copy),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let src = mixed(33, 7);
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&src).unwrap()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("exceeds 32 flattened ABI words")),
        "{diagnostics:?}"
    );
}

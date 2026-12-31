//! Normal original source-only call chronology; no backend publication.
#![cfg(all(
    feature = "own-o0-nominal-source-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0Route, compile_experimental_own_o0, model_experimental_own_o0_fixed_copy,
    model_experimental_own_o0_nominal_call_source,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{SelectedCopySourceEvent, trace_selected_copy};
fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let checked = rable_logic::verify(&p);
    checked
        .verified
        .unwrap_or_else(|| panic!("{source}: {:?}", checked.findings))
}
const SOURCE: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
enum N { Empty, Signed(i16), Flag(bool) }
enum Tag { First, Second }
struct Pair { x:u16, y:i16 }
#[verified] #[total] fn echo(m:M)->M ensures{result==old(m)} {return m;}
#[verified] #[total] fn choose(m:M, flag:bool)->M
    ensures{(flag && result==M::Flag(true)) || (!flag && result==old(m))}
{if flag{return M::Flag(true);} return m;}
#[verified] #[total] fn peer(n:N)->N ensures{result==old(n)}{return n;}
#[verified] #[total] fn tag_copy(t:Tag)->Tag ensures{result==old(t)}{return t;}
#[verified] #[total] fn score(p:Pair)->i16 ensures{result==p.y}{return p.y;}
#[verified] #[total] fn inspect(m:M)->i16 requires{is_variant(m,M::Signed)} ensures{result==payload(m,M::Signed,0)}{return payload(m,M::Signed,0);}
#[verified] #[total] fn main()->i16 ensures{result==-32768}{
    let a:M=M::Signed(-32768);let b:M=echo(a);let c:M=choose(b,true);
    let d:N=peer(N::Flag(true));let e:M=echo(c);let t:Tag=tag_copy(Tag::Second);
    let p:Pair=new Pair{x:7,y:-19};let s:i16=score(p);
    if t==Tag::Second {return inspect(b);} return 0;
}
"#;
#[test]
fn exact_normal_nominal_source_call_words_tags_peer_and_cfg_no_launch() {
    let p = proof(SOURCE);
    let detached = proof(SOURCE);
    let other = proof(&SOURCE.replace("x:7,y:-19", "x:9,y:-19"));
    let model = model_experimental_own_o0_nominal_call_source(&p).unwrap();
    let signed = (-32768i64) as u64;
    assert_eq!(model.source_result().words, [signed]);
    assert_eq!(model.calls().len(), 7);
    let calls = model.calls();
    assert_eq!(calls[0].arguments[0].words, [1, signed, 0]);
    assert_eq!(calls[0].result.words, [1, signed, 0]);
    assert_eq!(calls[1].arguments[0].words, [1, signed, 0]);
    assert_eq!(calls[1].arguments[1].words, [1]);
    assert_eq!(calls[1].result.words, [2, 0, 1]);
    assert_eq!(calls[2].result.words, [2, 0, 1]);
    assert_eq!(calls[3].result.words, [2, 0, 1]);
    assert_ne!(calls[2].result.ty, calls[3].result.ty);
    assert_eq!(calls[1].result.ty, calls[3].result.ty);
    assert_eq!(calls[4].result.words, [1]);
    assert_eq!(calls[5].arguments[0].words, [7, (-19i64) as u64]);
    assert_eq!(calls[5].result.words, [(-19i64) as u64]);
    assert_eq!(calls[6].arguments[0].words, [1, signed, 0]);
    assert_eq!(calls[6].result.words, [signed]);
    assert!(
        model
            .source_trace()
            .iter()
            .any(|e| matches!(e, SelectedCopySourceEvent::Branch { value: true, .. }))
    );
    let changed = model_experimental_own_o0_nominal_call_source(&other).unwrap();
    assert_eq!(changed.source_result(), model.source_result());
    assert_ne!(changed.calls(), model.calls());
    assert!(matches!(
        model.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        model.check_binding(&other),
        Err(OwnO0Error::BindingRejected(_))
    ));
    model.check_binding(&p).unwrap();
    // Existing ordinary source trace and both machine routes stay narrow.
    assert!(trace_selected_copy(p.program(), "main", &[], 100_000).is_err());
    assert!(model_experimental_own_o0_fixed_copy(&p).is_err());
    assert!(compile_experimental_own_o0(&p, OwnO0Route::NominalSumCopy).is_err());
}
#[test]
fn original_nominal_source_model_refuses_aggregate_payload_and_no_boundary() {
    let aggregate = r#"
struct Cell{x:u16}
enum Maybe{None,Some(Cell)}
#[verified] #[total] fn copy(v:Maybe)->Maybe ensures{is_variant(result,Maybe::None)==is_variant(v,Maybe::None)}{return v;}
#[verified] #[total] fn main()->u8 ensures{result==42}{let x:Maybe=Maybe::None;let y:Maybe=copy(x);return 42;}
"#;
    let only_local = r#"
enum Maybe{None,Some(i16)}
#[verified] #[total] fn scalar(v:u8)->u8 ensures{result==v}{return v;}
#[verified] #[total] fn main()->u8 ensures{result==42}{let x:Maybe=Maybe::Some(-1);return scalar(42);}
"#;
    let loop_graph = r#"
enum Maybe{None,Some(i16)}
#[verified] #[total] fn echo(v:Maybe)->Maybe ensures{result==old(v)}{return v;}
#[verified] #[total] fn loop_test(n:u8)->bool ensures{result}{let mut count:u8=n;let mut v:Maybe=Maybe::None;while count>0 invariant{is_variant(v,Maybe::None)} decreases{count}{v=Maybe::None;count=count-1;}return v==Maybe::None;}
#[verified] #[total] fn main()->u8 ensures{result==42}{let x:Maybe=Maybe::None;let y:Maybe=echo(x);let b:bool=loop_test(1);return 42;}
"#;
    for input in [aggregate, only_local, loop_graph] {
        let p = proof(input);
        assert!(matches!(
            model_experimental_own_o0_nominal_call_source(&p),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

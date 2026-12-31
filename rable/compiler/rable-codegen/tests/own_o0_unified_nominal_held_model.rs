//! Opaque retained-image independent nominal replay, never a publisher.
#![cfg(all(
    feature = "own-o0-nominal-unified-held-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, UnifiedNominalModelRoute, model_experimental_own_o0_nominal_call,
    model_experimental_own_o0_nominal_call_source, model_experimental_own_o0_nominal_copy_locals,
    model_experimental_own_o0_register_nominal_call,
    model_experimental_own_o0_unified_nominal_call, model_experimental_own_o0_unified_nominal_held,
    model_experimental_own_o0_wide_nominal_call,
};
use rable_logic::VerifiedProgram;
fn proof(src: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{src}: {:?}", result.findings))
}
fn source(width: usize, copy: bool, peer: i16) -> String {
    let formals = (0..width - 4)
        .map(|i| format!(",p{i}:u64"))
        .collect::<String>();
    let values = (0..width - 4)
        .map(|i| format!(",{}", 100 + i))
        .collect::<String>();
    let decl = if copy {
        "struct Pair{x:i16,peer:i16}"
    } else {
        ""
    };
    let value = if copy {
        format!(
            "let pair:Pair=new Pair{{x:-12345,peer:{peer}}};let a:[i16;2]=[pair.x,pair.peer];let b:[i16;2]=a;let y:i16=b[0];let m:M=M::Signed(y);"
        )
    } else {
        "let m:M=M::Signed(-12345);".to_owned()
    };
    format!(
        r#"
enum M {{Empty,Signed(i16),Flag(bool)}}
{decl}
#[verified] #[total] fn echo(a:M{formals})->M ensures{{result==old(a)}}{{return a;}}
#[verified] #[total] fn main()->i16 ensures{{result==-12345}}{{
{value} let r:M=echo(m{values});
 match r {{M::Signed(x)=>{{return x;}},M::Empty=>{{return 0;}},M::Flag(b)=>{{return 1;}}}}
}}
"#
    )
}
#[test]
fn exact_normal_held_nominal_selects_and_replays_all_six() {
    for (width, copy, route) in [
        (6, false, UnifiedNominalModelRoute::PureRegister6),
        (9, false, UnifiedNominalModelRoute::PureStack13),
        (32, false, UnifiedNominalModelRoute::PureStack32),
        (6, true, UnifiedNominalModelRoute::CopyLocalRegister6),
        (9, true, UnifiedNominalModelRoute::CopyLocalStack13),
        (32, true, UnifiedNominalModelRoute::CopyLocalStack32),
    ] {
        let src = source(width, copy, 7);
        let p = proof(&src);
        let model = model_experimental_own_o0_unified_nominal_held(&p).unwrap();
        let old = model_experimental_own_o0_unified_nominal_call(&p).unwrap();
        assert_eq!(model.report(), old.report());
        let report = model.report();
        assert_eq!(report.route, route);
        assert_eq!(report.largest_stored_signature_words, width);
        assert_eq!(report.largest_live_nominal_packet_words, width);
        let original = model_experimental_own_o0_nominal_call_source(&p).unwrap();
        assert_eq!(&report.matched.result, original.source_result());
        assert_eq!(&report.matched.calls, original.calls());
        assert_eq!(report.matched.result.words, [(-12345i64) as u64]);
        assert_eq!(
            report.matched.calls[0].result.words,
            [1, (-12345i64) as u64, 0]
        );
        assert_eq!(report.matched.hidden_store_events, 3);
        assert_eq!(
            report.matched.stack_word_events,
            width.saturating_sub(6) * 2
        );
        model.check_binding(&p).unwrap();
        assert!(matches!(
            model.check_binding(&proof(&src)),
            Err(OwnO0Error::BindingRejected(_))
        ));
        if copy {
            let same = model_experimental_own_o0_nominal_copy_locals(&p).unwrap();
            assert_eq!(report.matched, same.report().matched);
            assert_eq!(report.local_assignments, same.report().local_assignments);
            assert!(!report.local_assignments.is_empty());
            let other = proof(&source(width, true, 8));
            let changed = model_experimental_own_o0_unified_nominal_held(&other).unwrap();
            assert_eq!(changed.report().matched.result, report.matched.result);
            assert_ne!(changed.report().local_assignments, report.local_assignments);
            assert!(matches!(
                model.check_binding(&other),
                Err(OwnO0Error::BindingRejected(_))
            ));
        } else {
            assert!(report.local_assignments.is_empty());
            match route {
                UnifiedNominalModelRoute::PureRegister6 => assert_eq!(
                    &report.matched,
                    model_experimental_own_o0_register_nominal_call(&p)
                        .unwrap()
                        .report()
                ),
                UnifiedNominalModelRoute::PureStack13 => assert_eq!(
                    &report.matched,
                    model_experimental_own_o0_nominal_call(&p).unwrap().report()
                ),
                UnifiedNominalModelRoute::PureStack32 => assert_eq!(
                    &report.matched,
                    &model_experimental_own_o0_wide_nominal_call(&p)
                        .unwrap()
                        .report()
                        .matched
                ),
                _ => unreachable!(),
            }
        }
    }
}
#[test]
fn exact_normal_held_nominal_rejects_dead_only_wide_and_dead_copy_or_unsupported_local() {
    let base = source(6, false, 7);
    let dead=base.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn dead(a:M,p0:u64,p1:u64,p2:u64,p3:u64,p4:u64,p5:u64,p6:u64,p7:u64,p8:u64,p9:u64)->M ensures{result==old(a)}{return a;} #[verified] #[total] fn main()")
        .replace("let r:M=echo(m,100,101);","if false {let unused:M=dead(m,0,1,2,3,4,5,6,7,8,9);} let r:M=echo(m,100,101);");
    let p = proof(&dead);
    let source_only = model_experimental_own_o0_nominal_call_source(&p).unwrap();
    assert_eq!(source_only.calls().len(), 1);
    assert!(
        p.program()
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s,rable_mir::Statement::Call{function,..} if function=="dead"))
    );
    assert!(matches!(
        model_experimental_own_o0_unified_nominal_held(&p),
        Err(OwnO0Error::RouteRejected(_))
    ));
    for src in [
        base.replace("enum M {", "struct P{x:u8} enum M {")
            .replace("let m:M=", "if false{let q:P=new P{x:7};}let m:M="),
        source(9, true, 7).replace("let y:i16=b[0];", "let i:u64=0;let y:i16=b[i];"),
        source(9, true, 7).replace("let pair:Pair=", "let empty:[u8;0]=[];let pair:Pair="),
    ] {
        let p = proof(&src);
        assert!(
            matches!(
                model_experimental_own_o0_unified_nominal_held(&p),
                Err(OwnO0Error::RouteRejected(_))
            ),
            "{src}"
        );
    }
    let too_large = source(33, false, 7);
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&too_large).unwrap()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("exceeds 32 flattened ABI words"))
    );
}

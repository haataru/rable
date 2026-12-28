#![cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
//! Normal-library feature integration, not unit-test-only source wiring.
//! No files, linking, generated process, unsupported-route retry or fallback.
use rable_codegen::{OwnO0Error, OwnO0ObjectRoute, compile_experimental_own_o0_object};
use rable_logic::VerifiedProgram;
use rable_semantics::ScalarObservation;
fn proof(source: &str) -> VerifiedProgram {
    let ast = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&ast).unwrap();
    let report = rable_logic::verify(&program);
    report
        .verified
        .unwrap_or_else(|| panic!("object feature original proof: {:?}", report.findings))
}
fn rel(bytes: &[u8]) {
    assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(&bytes[16..20], &[1, 0, 62, 0]); // ET_REL x86-64
    assert_eq!(&bytes[24..40], &[0; 16]); // no process entry/program headers
    assert_eq!(&bytes[56..58], &[0; 2]);
}
#[test]
fn feature_selected_closed_objects_full_returns_and_exact_original_identity() {
    use OwnO0ObjectRoute::*;
    let source = "#[verified] #[total] fn unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn chosen()->u64 ensures{result==298}{return 298;}";
    let p = proof(source);
    let c = compile_experimental_own_o0_object(&p, ClosedScalar, "chosen", &[]).unwrap();
    rel(c.bytes());
    assert_eq!(c.route(), ClosedScalar);
    assert_eq!(c.selected_entry(), "chosen");
    assert_eq!(c.selected_source_id(), 1);
    assert_eq!(c.closed_return_word(), Some(298));
    assert!(c.modeled_words().is_empty());
    assert!(c.direct_observation().is_none());
    assert!(c.checked_observation().is_none());
    c.check_binding(&p, ClosedScalar, "chosen", &[]).unwrap();
    let detached = proof(source);
    assert!(matches!(
        c.check_binding(&detached, ClosedScalar, "chosen", &[]),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(c.check_binding(&p, ClosedScalar, "unused", &[]).is_err());
    assert!(c.check_binding(&p, CheckedScalar, "chosen", &[]).is_err());
    assert!(c.check_binding(&p, ClosedScalar, "chosen", &[0]).is_err());
    assert!(matches!(
        compile_experimental_own_o0_object(&p, ClosedScalar, "chosen", &[0]),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let direct = proof(
        "#[verified] #[total] fn leaf(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn chosen()->u64 ensures{result==298}{return leaf(298);}",
    );
    assert!(matches!(
        compile_experimental_own_o0_object(&direct, ClosedScalar, "chosen", &[]),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let c = compile_experimental_own_o0_object(&direct, ClosedScalarDirect, "chosen", &[]).unwrap();
    rel(c.bytes());
    assert_eq!(c.closed_return_word(), Some(298));
    assert_eq!(c.direct_observation().unwrap().max_depth, 2);
    assert!(c.checked_observation().is_none());
    c.check_binding(&direct, ClosedScalarDirect, "chosen", &[])
        .unwrap();
}
#[test]
fn feature_selected_checked_sample_full_status_value_and_late_stack_rejection() {
    use OwnO0ObjectRoute::*;
    let source = "#[verified] #[total] fn unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn chosen(a:bool,b:i8,c:u8,d:i16,e:u16,f:u32,g:i32,h:u64)->u64 ensures{result==h}{return h;}";
    let p = proof(source);
    let words = [
        1,
        (-128i64) as u64,
        255,
        (-32768i64) as u64,
        65535,
        u32::MAX as u64,
        (i32::MIN as i64) as u64,
        u64::MAX,
    ];
    let c = compile_experimental_own_o0_object(&p, CheckedScalar, "chosen", &words).unwrap();
    rel(c.bytes());
    assert_eq!(c.route(), CheckedScalar);
    assert_eq!(c.selected_source_id(), 1);
    assert_eq!(c.modeled_words(), &words);
    assert!(c.closed_return_word().is_none());
    assert!(c.direct_observation().is_none());
    assert_eq!(
        c.checked_observation(),
        Some(&ScalarObservation {
            status: 0,
            value: u64::MAX
        })
    );
    c.check_binding(&p, CheckedScalar, "chosen", &words)
        .unwrap();
    let mut invalid = words;
    invalid[6] = 0x80000000;
    let bad = compile_experimental_own_o0_object(&p, CheckedScalar, "chosen", &invalid).unwrap();
    assert_eq!(bad.bytes(), c.bytes());
    assert_eq!(bad.modeled_words(), &invalid);
    assert_eq!(
        bad.checked_observation(),
        Some(&ScalarObservation {
            status: 1,
            value: 0
        })
    );
    assert!(
        c.check_binding(&p, CheckedScalar, "chosen", &invalid)
            .is_err()
    );
    assert!(
        bad.check_binding(&p, CheckedScalar, "chosen", &words)
            .is_err()
    );
    let detached = proof(source);
    assert!(
        c.check_binding(&detached, CheckedScalar, "chosen", &words)
            .is_err()
    );
    assert!(matches!(
        compile_experimental_own_o0_object(&p, CheckedScalar, "chosen", &words[..7]),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_o0_object(&p, ClosedScalar, "chosen", &[]),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let negative =
        proof("#[verified] #[total] fn chosen(x:i16)->i16 ensures{result==x}{return x;}");
    let c = compile_experimental_own_o0_object(
        &negative,
        CheckedScalar,
        "chosen",
        &[(-32768i64) as u64],
    )
    .unwrap();
    assert_eq!(
        c.checked_observation(),
        Some(&ScalarObservation {
            status: 0,
            value: (-32768i64) as u64
        })
    );
    let unsupported = proof("#[verified] #[total] fn chosen() {}");
    assert!(matches!(
        compile_experimental_own_o0_object(&unsupported, ClosedScalar, "chosen", &[]),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_o0_object(&unsupported, CheckedScalar, "chosen", &[]),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn feature_selected_wide_direct_explicit_six_eight_thirty_two_word_routes() {
    use OwnO0ObjectRoute::*;
    use rable_semantics::O0CallEvent;
    for (arity, route) in [
        (6, ClosedWideDirect),
        (8, ClosedWideDirectStack8),
        (32, ClosedWideDirectStack32),
    ] {
        let formals = (0..arity - 1)
            .map(|i| format!("a{i}:u64"))
            .chain(["last:i16".to_string()])
            .collect::<Vec<_>>()
            .join(",");
        let args = |base: u64| {
            (base..base + arity as u64 - 1)
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(",")
        };
        let source = format!(
            "#[verified] #[total] fn unused()->u64 ensures{{result==0}}{{return 0;}}
             #[verified] #[total] fn leaf({formals})->i16 ensures{{result==last}}{{return last;}}
             #[verified] #[total] fn chosen()->i16 ensures{{result==-32768}}{{let x:i16=leaf({},-32768);return leaf({},x);}}",
            args(1), args(101)
        );
        let p = proof(&source);
        let c = compile_experimental_own_o0_object(&p, route, "chosen", &[]).unwrap();
        rel(c.bytes());
        assert_eq!(c.route(), route);
        assert_eq!(c.selected_entry(), "chosen");
        assert_eq!(c.selected_source_id(), 2);
        let full = (-32768i64) as u64;
        assert_eq!(c.closed_return_word(), Some(full));
        assert!(c.modeled_words().is_empty());
        assert!(c.checked_observation().is_none());
        let observed = c.direct_observation().unwrap();
        assert_eq!(observed.max_depth, 2);
        assert_eq!(
            observed
                .events
                .iter()
                .filter_map(|e| if let O0CallEvent::Enter { function, args, .. } = e {
                    Some((*function, args.clone()))
                } else {
                    None
                })
                .collect::<Vec<_>>(),
            [
                (2, vec![]),
                (1, (1..arity as u64).chain([full]).collect()),
                (1, (101..101 + arity as u64 - 1).chain([full]).collect()),
            ]
        );
        assert_eq!(
            observed
                .events
                .iter()
                .filter(|e| matches!(e, O0CallEvent::Destination{value,..} if *value==full))
                .count(),
            2
        );
        c.check_binding(&p, route, "chosen", &[]).unwrap();
        assert_eq!(
            c.bytes(),
            compile_experimental_own_o0_object(&p, route, "chosen", &[])
                .unwrap()
                .bytes()
        );
        assert!(
            c.check_binding(&proof(&source), route, "chosen", &[])
                .is_err()
        );
        assert!(c.check_binding(&p, route, "unused", &[]).is_err());
        assert!(c.check_binding(&p, route, "chosen", &[0]).is_err());
        assert!(compile_experimental_own_o0_object(&p, route, "chosen", &[0]).is_err());
        for (limit, alternative) in [
            (6, ClosedWideDirect),
            (8, ClosedWideDirectStack8),
            (32, ClosedWideDirectStack32),
        ] {
            if alternative != route {
                assert!(c.check_binding(&p, alternative, "chosen", &[]).is_err());
            }
            if arity > limit {
                assert!(matches!(
                    compile_experimental_own_o0_object(&p, alternative, "chosen", &[]),
                    Err(OwnO0Error::RouteRejected(_))
                ));
            }
        }
        assert!(compile_experimental_own_o0_object(&p, ClosedScalarDirect, "chosen", &[]).is_err());
        assert!(compile_experimental_own_o0_object(&p, CheckedScalar, "chosen", &[]).is_err());
    }
}

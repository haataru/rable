use rable_logic::pure_prefix_continuation::{
    PurePrefixContinuationError, PurePrefixReferenceError, TransportStatus,
    verify_pure_prefix_continuation,
};
use rable_mir::{
    RawModuleUnit,
    pure_prefix_continuation::{MAX_APPLICATION_STATUS, PurePrefixContinuation, lower_project},
};

fn unit(path: &[&str], source: &str) -> RawModuleUnit {
    RawModuleUnit {
        path: path.iter().map(|p| (*p).to_string()).collect(),
        file: rable_syntax::parse_project_module(source).expect("ordinary fixture parses"),
        offset: 0,
    }
}
fn plan(source: &str, entry: &str, limit: u64) -> PurePrefixContinuation {
    lower_project(vec![unit(&[], source)], entry, limit).unwrap()
}
fn reject_proof(source: &str, entry: &str, limit: u64) {
    // These are actual well-typed ordinary projections. The symbolic wrapper
    // must reject them; a mere frontend/fixture rejection is not the test.
    let p = plan(source, entry, limit);
    assert!(matches!(
        verify_pure_prefix_continuation(&p),
        Err(PurePrefixContinuationError::Ordinary(_))
    ));
}

#[test]
fn actual_selected_pure_helper_and_imported_algorithm_are_proved_on_full_domain() {
    // The selected root helper calls a different ordinary module function.
    // Its result varies with actual lo, hi and used, rather than a fixed exit.
    let root = r#"
        mod algorithms;
        use crate::algorithms::score as classify;
        #[verified] #[total] fn analyze(left:u64,right:u64,count:u64)->u8
            requires{count<=16} ensures{result<=3}
        {return classify(left,right,count);}
        #[verified] #[total] fn other(lo:u64,hi:u64,used:u64)->u8
            requires{used<=16} ensures{result==42}
        {return 42;}
    "#;
    let child = r#"
        #[verified] #[total] pub fn score(lo:u64,hi:u64,used:u64)->u8
            requires{used<=16} ensures{result<=3}
        {if used==0{return 0;} if lo==hi{return 1;} if lo<hi{return 2;} return 3;}
    "#;
    let units = || vec![unit(&[], root), unit(&["algorithms"], child)];
    for limit in [0, 1, 16] {
        let p = lower_project(units(), "analyze", limit).unwrap();
        let proof = verify_pure_prefix_continuation(&p).unwrap();
        assert_eq!(proof.plan().entry_name(), "analyze");
        assert_eq!(proof.plan().limit(), limit);
        assert_eq!(proof.interpret_words(u64::MAX, 17, 0).unwrap().value(), 0);
        if limit > 0 {
            assert_eq!(
                proof
                    .interpret_words(u64::MAX, u64::MAX, 1)
                    .unwrap()
                    .value(),
                1
            );
            assert_eq!(proof.interpret_words(0, u64::MAX, 1).unwrap().value(), 2);
            assert_eq!(
                proof.interpret_words(u64::MAX, 0, limit).unwrap().value(),
                3
            );
        }
        assert_eq!(
            proof.interpret_words(0, 0, limit + 1),
            Err(PurePrefixReferenceError::Domain)
        );
        assert!(
            proof
                .findings()
                .iter()
                .all(|finding| finding.verdict == rable_logic::Verdict::Proved)
        );
    }
    let p = lower_project(units(), "other", 16).unwrap();
    let proof = verify_pure_prefix_continuation(&p).unwrap();
    assert_eq!(proof.interpret_words(0, u64::MAX, 16).unwrap().value(), 42);
    // An imported alias is not a declaration of the selected root entry.
    assert!(lower_project(units(), "classify", 16).is_err());
}

#[test]
fn symbolic_wrapper_cannot_copy_or_assume_helper_preconditions() {
    let narrow = r#"
        #[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8
          requires{used<=4} ensures{result==1} {return 1;}
    "#;
    assert!(verify_pure_prefix_continuation(&plan(narrow, "analyze", 4)).is_ok());
    reject_proof(narrow, "analyze", 5);
    // A real zero-length canonical snapshot would have both lanes zero;
    // this proof deliberately admits arbitrary lane values as overapproximation.
    reject_proof(
        r#"#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8
        requires{lo==0} ensures{result==0}{return 0;}"#,
        "analyze",
        0,
    );
    reject_proof(
        r#"#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8
        requires{false} ensures{result==0}{return 0;}"#,
        "analyze",
        16,
    );
}

#[test]
fn ordinary_result_bound_and_false_contracts_must_be_symbolically_proved() {
    for code in [128, 255] {
        let bad = format!(
            "#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8 ensures{{result=={code}}}{{return {code};}}"
        );
        reject_proof(&bad, "analyze", 16);
    }
    reject_proof(
        r#"#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8 ensures{result==1}{return 0;}"#,
        "analyze",
        16,
    );
    // A bad ordinary lowered declaration cannot be skipped merely because
    // it is not the selected continuation root.
    reject_proof(
        r#"
      #[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8 ensures{result==127}{return 127;}
      #[verified] #[total] fn unused()->u8 ensures{result==0}{return 1;}
    "#,
        "analyze",
        16,
    );
    let p = plan(
        r#"#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8 ensures{result==127}{return 127;}"#,
        "analyze",
        16,
    );
    let proof = verify_pure_prefix_continuation(&p).unwrap();
    assert_eq!(
        proof
            .interpret_words(u64::MAX, u64::MAX, 16)
            .unwrap()
            .value(),
        MAX_APPLICATION_STATUS
    );
}

#[test]
fn wrong_signature_identity_effects_and_bounds_reject_before_proof() {
    for source in [
        "#[verified] #[total] fn analyze(lo:u8,hi:u64,used:u64)->u8{return 0;}",
        "#[verified] #[total] fn analyze(lo:u64,hi:u64)->u8{return 0;}",
        "#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u64{return 0;}",
        "#[total] fn analyze(lo:u64,hi:u64,used:u64)->u8{return 0;}",
        "#[verified] fn analyze(lo:u64,hi:u64,used:u64)->u8{return 0;}",
        "#[verified] fn analyze(lo:u64,hi:u64,used:u64)->u8 effects [Io]{return 0;}",
        "#[verified] #[total] fn other(lo:u64,hi:u64,used:u64)->u8{return 0;}",
    ] {
        assert!(
            lower_project(vec![unit(&[], source)], "analyze", 16).is_err(),
            "accepted {source}"
        );
    }
    let source = "#[verified] #[total] fn analyze(lo:u64,hi:u64,used:u64)->u8{return 0;}";
    assert!(lower_project(vec![unit(&[], source)], "analyze", 17).is_err());
    assert!(lower_project(vec![unit(&[], source)], "__rable_prefix_continuation", 16).is_err());
    assert!(lower_project(vec![unit(&[], source)], "crate::analyze", 16).is_err());
    let root = "mod child; use crate::child::analyze;";
    let child = "#[verified] #[total] pub fn analyze(lo:u64,hi:u64,used:u64)->u8{return 0;}";
    assert!(
        lower_project(
            vec![unit(&[], root), unit(&["child"], child)],
            "analyze",
            16
        )
        .is_err()
    );
}

#[test]
fn proposed_typed_transport_tagging_is_disjoint_and_rejects_non_driver_codes() {
    for driver_code in 0..=u8::MAX {
        match TransportStatus::from_driver_code(driver_code) {
            Some(transport) => {
                assert!((2..=7).contains(&driver_code));
                assert_eq!(transport.tagged_code(), 128 + driver_code);
                assert!(transport.tagged_code() > MAX_APPLICATION_STATUS);
            }
            None => assert!(!(2..=7).contains(&driver_code)),
        }
    }
}

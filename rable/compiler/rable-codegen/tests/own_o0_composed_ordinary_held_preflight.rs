#![cfg(all(
    feature = "own-o0-composed-ordinary-held-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R,
    with_experimental_own_composed_ordinary_held_preflight as check,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
const TAKE: &str = include_str!("../../rable-logic/tests/fixtures/typed_sample_take_return.rb");
fn proof(s: &str) -> VerifiedSequenceModule {
    verify_sequence_module(&owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap())
        .unwrap()
}
#[test]
fn original_composed_held_preflight_replays_nominal_peers_and_repeated_take_no_launch() {
    let nominal = FACTORY.replace("173", "139").replace("-32768", "-1234")
        .replace("struct Sample { valid:bool, reading:i16, code:u8 }",
        "struct Sample { valid:bool, reading:i16, code:u8 }\nstruct Twin { valid:bool, reading:i16, code:u8 }")
        .replace("let peer:Vec<Sample>=vec_empty::<Sample>();", "let peer:Vec<Twin>=vec_empty::<Twin>();");
    let repeated = TAKE
        .replace(
            "let observed:Sample=vec_at(&expanded,0);",
            "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);",
        )
        .replace("vec_drop(expanded)", "vec_drop(repeated)");
    for (s, counts, exit, consumption) in [
        (nominal, (4, 1, 2), 139, (2, 0)),
        (repeated, (8, 4, 3), 173, (2, 1)),
    ] {
        let p = proof(&s);
        let detached = proof(&s);
        check(&p, |d| {
            assert_eq!(d.route(), R::ComposedOrdinary);
            assert_eq!(d.history_counts(), counts);
            assert_eq!(d.expected_normal_exit(), exit);
            assert_eq!(d.modeled_allocation_consumption(), consumption);
            assert_eq!(d.modeled_normal_activations(), 3);
            assert!(d.modeled_instruction_count() > 0);
            assert_eq!(d.expected_stdin_contents(), b"");
            assert_eq!(d.expected_initial_offsets(), (0, 0, 0));
            assert_eq!(d.expected_output_lengths(), (0, 0));
            assert_eq!(d.legacy_deadline(), std::time::Duration::from_secs(5));
            assert_eq!(d.legacy_file_size_limit(), 4096);
            assert_eq!(d.legacy_core_limit(), 0);
            assert!(matches!(
                d.check_binding(&detached, R::ComposedOrdinary),
                Err(OwnO0Error::BindingRejected(_))
            ));
            for wrong in [
                R::SingleOrdinary,
                R::SingleReplace,
                R::SinglePop,
                R::SingleMixed,
                R::ComposedMixed,
            ] {
                assert!(matches!(
                    d.check_binding(&p, wrong),
                    Err(OwnO0Error::BindingRejected(_))
                ));
            }
            d.check_binding(&p, R::ComposedOrdinary)
        })
        .unwrap();
    }
}

#[test]
fn original_composed_held_preflight_refuses_other_shapes_and_never_retries() {
    let outside = TAKE
        .replace("proof_cap(result)==2", "proof_cap(result)==17")
        .replace(
            "vec_try_reserve(&mut buffer,2)",
            "vec_try_reserve(&mut buffer,17)",
        );
    for s in [
        outside.as_str(),
        include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb"),
        include_str!("../../../examples/closed-typed-sequence/mixed-status.rb"),
        include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb"),
    ] {
        let p = proof(s);
        let mut called = false;
        let result = check(&p, |_| {
            called = true;
            Ok(())
        });
        assert!(matches!(result, Err(OwnO0Error::RouteRejected(_))));
        assert!(!called);
    }
    let p = proof(TAKE);
    let mut calls = 0;
    let result: Result<(), _> = check(&p, |_| {
        calls += 1;
        Err(OwnO0Error::BindingRejected("callback sentinel".into()))
    });
    assert!(
        matches!(result, Err(OwnO0Error::BindingRejected(ref why)) if why == "callback sentinel")
    );
    assert_eq!(calls, 1);
}

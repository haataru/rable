#![cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]

// This is an integration test: the dependency library is compiled with the
// feature, but without cfg(test). An accidental unit-test-only implementation
// cannot satisfy these imports or calls.
use rable_codegen::{OwnO0Error, OwnO0Route, compile_experimental_own_o0};
use rable_logic::VerifiedProgram;

fn proof(source: &str) -> VerifiedProgram {
    let syntax = rable_syntax::parse(source).unwrap();
    let mir = rable_mir::lower(&syntax).unwrap();
    rable_logic::verify(&mir).verified.unwrap()
}

#[test]
fn normal_library_feature_emits_and_independently_models_original_closed_mir() {
    use OwnO0Route::*;
    let a = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==298}{let x:u64=149;return x*2;}",
    );
    let other = proof("#[verified] #[total] fn main()->u64 ensures{result==298}{return 298;}");
    let duplicate_token = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==298}{let x:u64=149;return x*2;}",
    );
    let owned = compile_experimental_own_o0(&a, ClosedScalar).unwrap();
    assert_eq!(owned.route(), ClosedScalar);
    assert_eq!(owned.full_return_word(), 298);
    assert_eq!(owned.modeled_exit_status(), 42);
    assert_eq!(&owned.bytes()[..4], b"\x7fELF");
    assert_eq!(
        owned.bytes(),
        compile_experimental_own_o0(&a, ClosedScalar)
            .unwrap()
            .bytes()
    );
    assert_ne!(
        owned.bytes(),
        compile_experimental_own_o0(&other, ClosedScalar)
            .unwrap()
            .bytes()
    );
    assert!(owned.check_binding(&a, ClosedScalar).is_ok());
    assert!(matches!(
        owned.check_binding(&other, ClosedScalar),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        owned.check_binding(&duplicate_token, ClosedScalar),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        owned.check_binding(&a, ClosedWidth),
        Err(OwnO0Error::BindingRejected(_))
    ));

    let signed =
        proof("#[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=0;return ~x;}");
    let unsigned = proof("#[verified] #[total] fn main()->u8 ensures{result==255}{return 255;}");
    let signed_image = compile_experimental_own_o0(&signed, ClosedWidth).unwrap();
    let unsigned_image = compile_experimental_own_o0(&unsigned, ClosedWidth).unwrap();
    assert_eq!(signed_image.full_return_word(), u64::MAX);
    assert_eq!(unsigned_image.full_return_word(), 255);
    assert_eq!(signed_image.modeled_exit_status(), 255);
    assert_eq!(unsigned_image.modeled_exit_status(), 255);
    assert_ne!(signed_image.bytes(), unsigned_image.bytes());
    assert!(matches!(
        compile_experimental_own_o0(&signed, ClosedScalar),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(signed_image.check_binding(&signed, ClosedWidth).is_ok());
}

#[test]
fn experimental_selection_is_never_an_implicit_other_producer() {
    use OwnO0Route::*;
    let direct = proof(
        "#[verified] #[total] fn id(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==42}{return id(42);}",
    );
    let looped = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
    );
    let copy = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}",
    );
    for original in [&direct, &looped, &copy] {
        for route in [ClosedScalar, ClosedWidth] {
            assert!(matches!(
                compile_experimental_own_o0(original, route),
                Err(OwnO0Error::RouteRejected(_))
            ));
        }
    }
}

#[test]
fn normal_library_direct_and_ranked_routes_retain_actual_full_source_chronology() {
    use OwnO0Route::*;
    let narrow = proof(
        "#[verified] #[total] fn id(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn helper(x:u64)->u64 ensures{result==x}{return id(x);} #[verified] #[total] fn main()->u64 ensures{result==298}{return helper(298);}",
    );
    let narrow_image = compile_experimental_own_o0(&narrow, ClosedScalarDirect).unwrap();
    assert_eq!(narrow_image.full_return_word(), 298);
    assert_eq!(narrow_image.modeled_exit_status(), 42);
    assert_eq!(narrow_image.direct_observation().unwrap().max_depth, 3);
    assert!(!narrow_image.direct_observation().unwrap().events.is_empty());
    assert!(narrow_image.loop_observation().is_none());
    assert!(
        narrow_image
            .check_binding(&narrow, ClosedScalarDirect)
            .is_ok()
    );
    assert!(narrow_image.check_binding(&narrow, WideDirect).is_err());
    assert!(matches!(
        compile_experimental_own_o0(&narrow, ClosedScalar),
        Err(OwnO0Error::RouteRejected(_))
    ));

    let mixed = proof(
        "#[verified] #[total] fn id(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return id(x,true,u);}",
    );
    let wide_image = compile_experimental_own_o0(&mixed, WideDirect).unwrap();
    assert_eq!(wide_image.full_return_word(), u64::MAX);
    assert_eq!(wide_image.modeled_exit_status(), 255);
    let observed = wide_image.direct_observation().unwrap();
    assert_eq!(observed.max_depth, 2);
    assert!(observed.events.iter().any(|event| matches!(event, rable_semantics::O0CallEvent::Enter { args, .. } if args == &[u64::MAX, 1, 65535])));
    assert!(wide_image.check_binding(&mixed, WideDirect).is_ok());
    assert!(matches!(
        compile_experimental_own_o0(&mixed, ClosedScalarDirect),
        Err(OwnO0Error::RouteRejected(_))
    ));

    let looped = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
    );
    let loop_image = compile_experimental_own_o0(&looped, RankedScalarLoop).unwrap();
    assert_eq!(loop_image.full_return_word(), 3);
    assert!(loop_image.direct_observation().is_none());
    let edges = loop_image.loop_observation().unwrap();
    assert!(
        edges
            .events
            .iter()
            .any(|event| matches!(event, rable_semantics::O0LoopEvent::Edge { .. }))
    );
    assert!(loop_image.check_binding(&looped, RankedScalarLoop).is_ok());
    assert!(matches!(
        compile_experimental_own_o0(&looped, ClosedWidth),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_o0(&narrow, RankedScalarLoop),
        Err(OwnO0Error::RouteRejected(_))
    ));

    let unsupported = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}",
    );
    for route in [ClosedScalarDirect, WideDirect, RankedScalarLoop] {
        assert!(matches!(
            compile_experimental_own_o0(&unsupported, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

#[test]
fn normal_library_copy_routes_retain_full_stage_and_selected_index_chronology() {
    use OwnO0Route::*;
    use rable_semantics::CopyMachineEvent;
    let fixed = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}",
    );
    let fixed_image = compile_experimental_own_o0(&fixed, FixedCopy).unwrap();
    assert_eq!(fixed_image.full_return_word(), 42);
    assert_eq!(fixed_image.route(), FixedCopy);
    assert_eq!(&fixed_image.bytes()[..4], b"\x7fELF");
    assert!(
        fixed_image
            .copy_observation()
            .unwrap()
            .events
            .iter()
            .any(|e| matches!(e, CopyMachineEvent::Stage { rhs, .. } if rhs == &[7,42]))
    );
    assert!(
        fixed_image
            .copy_observation()
            .unwrap()
            .events
            .iter()
            .all(|e| !matches!(e, CopyMachineEvent::Selected { .. }))
    );
    assert!(fixed_image.check_binding(&fixed, FixedCopy).is_ok());
    assert!(fixed_image.check_binding(&fixed, DynamicCopy).is_err());
    assert!(fixed_image.direct_observation().is_none());
    assert!(fixed_image.loop_observation().is_none());

    let dynamic = proof(
        "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}",
    );
    let dynamic_image = compile_experimental_own_o0(&dynamic, DynamicCopy).unwrap();
    assert_eq!(dynamic_image.full_return_word(), 42);
    assert_eq!(dynamic_image.route(), DynamicCopy);
    let events = &dynamic_image.copy_observation().unwrap().events;
    assert!(
        events
            .iter()
            .any(|e| matches!(e, CopyMachineEvent::Selected { index: 2, .. }))
    );
    assert!(
        events
            .iter()
            .any(|e| matches!(e, CopyMachineEvent::Selected { index: 1, .. }))
    );
    assert_ne!(dynamic_image.bytes(), fixed_image.bytes());
    assert!(dynamic_image.check_binding(&dynamic, DynamicCopy).is_ok());
    assert!(dynamic_image.check_binding(&fixed, DynamicCopy).is_err());
    assert!(matches!(
        compile_experimental_own_o0(&dynamic, FixedCopy),
        Err(OwnO0Error::RouteRejected(_))
    ));
    for route in [
        ClosedScalar,
        ClosedWidth,
        ClosedScalarDirect,
        WideDirect,
        RankedScalarLoop,
    ] {
        assert!(matches!(
            compile_experimental_own_o0(&dynamic, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
}

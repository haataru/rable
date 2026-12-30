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

#[test]
fn normal_library_sum_and_fixed_shared_array_routes_retain_exact_source_observations() {
    use OwnO0Route::*;
    use rable_semantics::CopyMachineEvent;
    let source="enum Reply { Empty, Fail(u8), Ok(i16,bool) }
      #[verified] #[total] fn main()->i16 ensures{result==301}{
        let mut r:Reply=Reply::Ok(301,true);let b:Reply=r;r=Reply::Fail(7);
        match b {Reply::Empty=>{return 0;},Reply::Fail(code)=>{return 1;},Reply::Ok(value,ready)=>{if ready{return value;}return 2;}}
      }";
    let sum = proof(source);
    let image = compile_experimental_own_o0(&sum, NominalSumCopy).unwrap();
    assert_eq!(image.route(), NominalSumCopy);
    assert_eq!(image.full_return_word(), 301);
    assert_eq!(image.modeled_exit_status(), 45);
    assert_eq!(&image.bytes()[..4], b"\x7fELF");
    assert_eq!(
        image.bytes(),
        compile_experimental_own_o0(&sum, NominalSumCopy)
            .unwrap()
            .bytes()
    );
    let events = &image.copy_observation().unwrap().events;
    assert!(
        events
            .iter()
            .any(|e| matches!(e,CopyMachineEvent::Stage{rhs,..} if rhs==&[2,0,301,1]))
    );
    assert!(
        events
            .iter()
            .any(|e| matches!(e,CopyMachineEvent::Stage{rhs,..} if rhs==&[1,7,0,0]))
    );
    assert!(image.direct_observation().is_none());
    assert!(image.loop_observation().is_none());
    assert!(image.shared_array_observation().is_none());
    image.check_binding(&sum, NominalSumCopy).unwrap();
    assert!(image.check_binding(&proof(source), NominalSumCopy).is_err());
    assert!(image.check_binding(&sum, FixedCopy).is_err());
    for route in [ClosedWidth, FixedCopy, DynamicCopy, FixedSharedArray] {
        assert!(matches!(
            compile_experimental_own_o0(&sum, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }

    let source="#[total] fn read(a:&[u64;3])->u64 ensures{result==(*a)[1]}{return (*a)[1];}
      #[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{
        let a:[u64;3]=[1,73,3];let b:[u64;3]=[4,18446744073709551615,6];let x:u64=read(&a);let y:u64=read(&b);return read(&b);
      }";
    let shared = proof(source);
    let image = compile_experimental_own_o0(&shared, FixedSharedArray).unwrap();
    assert_eq!(image.route(), FixedSharedArray);
    assert_eq!(image.full_return_word(), u64::MAX);
    assert_eq!(image.modeled_exit_status(), 255);
    assert_eq!(&image.bytes()[..4], b"\x7fELF");
    assert_eq!(
        image.bytes(),
        compile_experimental_own_o0(&shared, FixedSharedArray)
            .unwrap()
            .bytes()
    );
    let reads = &image.shared_array_observation().unwrap().reads;
    assert_eq!(
        reads
            .iter()
            .map(|r| (r.words.clone(), r.index, r.result))
            .collect::<Vec<_>>(),
        [
            (vec![1, 73, 3], 1, 73),
            (vec![4, u64::MAX, 6], 1, u64::MAX),
            (vec![4, u64::MAX, 6], 1, u64::MAX)
        ]
    );
    assert_ne!(reads[0].owner, reads[1].owner);
    assert_eq!(reads[1].owner, reads[2].owner);
    assert!(image.direct_observation().is_none());
    assert!(image.loop_observation().is_none());
    assert!(image.copy_observation().is_none());
    image.check_binding(&shared, FixedSharedArray).unwrap();
    assert!(
        image
            .check_binding(&proof(source), FixedSharedArray)
            .is_err()
    );
    assert!(image.check_binding(&shared, NominalSumCopy).is_err());
    for route in [ClosedScalarDirect, WideDirect, FixedCopy, NominalSumCopy] {
        assert!(matches!(
            compile_experimental_own_o0(&shared, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    let dynamic=proof("#[total] fn measure(s:&[u8])->u64 ensures{result==(*s).len()}{return (*s).len();}
      #[verified] #[total] fn main()->u64 ensures{result==2}{let a:[u8;2]=[1,2];return measure(&a[0..2]);}");
    assert!(matches!(
        compile_experimental_own_o0(&dynamic, FixedSharedArray),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn explicit_sealed_publication_preserves_all_original_modeled_artifacts() {
    use OwnO0Route::*;
    use rable_codegen::publish_experimental_own_o0;
    use std::{fs, os::unix::fs::MetadataExt};
    // Each route has a source already admitted by its exact original
    // normal-library model gate; no generated process is executed.
    let cases = [
        (
            ClosedScalar,
            "#[verified] #[total] fn main()->u64 ensures{result==298}{let x:u64=149;return x*2;}",
            298,
        ),
        (
            ClosedWidth,
            "#[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=0;return ~x;}",
            u64::MAX,
        ),
        (
            ClosedScalarDirect,
            "#[verified] #[total] fn id(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==42}{return id(42);}",
            42,
        ),
        (
            WideDirect,
            "#[verified] #[total] fn id(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return id(x,true,u);}",
            u64::MAX,
        ),
        (
            RankedScalarLoop,
            "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
            3,
        ),
        (
            FixedCopy,
            "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}",
            42,
        ),
        (
            DynamicCopy,
            "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}",
            42,
        ),
        (
            NominalSumCopy,
            "enum Reply { Empty, Fail(u8), Ok(i16,bool) }
              #[verified] #[total] fn main()->i16 ensures{result==301}{
                let mut r:Reply=Reply::Ok(301,true);let b:Reply=r;r=Reply::Fail(7);
                match b {Reply::Empty=>{return 0;},Reply::Fail(code)=>{return 1;},Reply::Ok(value,ready)=>{if ready{return value;}return 2;}}
              }",
            301,
        ),
        (
            FixedSharedArray,
            "#[total] fn read(a:&[u64;3])->u64 ensures{result==(*a)[1]}{return (*a)[1];}
              #[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{
                let a:[u64;3]=[1,73,3];let b:[u64;3]=[4,18446744073709551615,6];let x:u64=read(&a);let y:u64=read(&b);return read(&b);
              }",
            u64::MAX,
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (i, (route, source, full)) in cases.into_iter().enumerate() {
        let p = proof(source);
        let artifact = compile_experimental_own_o0(&p, route).unwrap();
        assert_eq!(artifact.full_return_word(), full);
        let output = dir.path().join(format!("case-{i}"));
        publish_experimental_own_o0(&artifact, &p, route, &output).unwrap();
        assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
        let meta = fs::symlink_metadata(&output).unwrap();
        assert!(meta.is_file());
        assert_eq!(meta.nlink(), 1);
        assert_eq!(meta.mode() & 0o500, 0o500);
        assert_eq!(meta.mode() & 0o7022, 0);
        // Temporary directory entries have disappeared.
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), i + 1);
    }
}

#[test]
fn explicit_sealed_publication_rejects_detached_routes_and_preserves_existing_paths() {
    use OwnO0Route::*;
    use rable_codegen::{OwnO0PublishError, publish_experimental_own_o0};
    use std::{
        ffi::OsString,
        fs,
        os::unix::{
            ffi::OsStringExt,
            fs::{MetadataExt, symlink},
        },
    };
    let source = "#[verified] #[total] fn main()->u64 ensures{result==298}{return 298;}";
    let p = proof(source);
    let detached = proof(source);
    let artifact = compile_experimental_own_o0(&p, ClosedScalar).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("not-created");
    assert!(matches!(
        publish_experimental_own_o0(&artifact, &detached, ClosedScalar, &output),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert!(matches!(
        publish_experimental_own_o0(&artifact, &p, ClosedWidth, &output),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert!(fs::symlink_metadata(&output).is_err());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);

    let existing = dir.path().join("existing");
    fs::write(&existing, b"old bytes").unwrap();
    let old = fs::symlink_metadata(&existing).unwrap();
    let dangling = dir.path().join("dangling");
    let missing = dir.path().join("missing");
    symlink(&missing, &dangling).unwrap();
    let subdir = dir.path().join("directory");
    fs::create_dir(&subdir).unwrap();
    let absent_parent = missing.join("child");
    for destination in [&existing, &dangling, &subdir, &absent_parent] {
        assert!(matches!(
            publish_experimental_own_o0(&artifact, &p, ClosedScalar, destination),
            Err(OwnO0PublishError::OutputRejected(_))
        ));
    }
    assert_eq!(fs::read(&existing).unwrap(), b"old bytes");
    let now = fs::symlink_metadata(&existing).unwrap();
    assert_eq!(
        (now.dev(), now.ino(), now.mode()),
        (old.dev(), old.ino(), old.mode())
    );
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    assert!(fs::symlink_metadata(&missing).is_err());
    assert!(subdir.is_dir());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);

    // Non-UTF-8 paths must never be round-tripped through display text.
    let raw = dir.path().join(OsString::from_vec(b"own-\xff".to_vec()));
    publish_experimental_own_o0(&artifact, &p, ClosedScalar, &raw).unwrap();
    assert_eq!(fs::read(&raw).unwrap(), artifact.bytes());
    let published = fs::symlink_metadata(&raw).unwrap();
    assert!(matches!(
        publish_experimental_own_o0(&artifact, &p, ClosedScalar, &raw),
        Err(OwnO0PublishError::OutputRejected(_))
    ));
    assert_eq!(fs::read(&raw).unwrap(), artifact.bytes());
    assert_eq!(fs::symlink_metadata(&raw).unwrap().ino(), published.ino());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 4);
}

#[test]
fn normal_library_nominal_unit_enum_tags_and_exact_proof_binding() {
    use rable_semantics::CopyMachineEvent;
    let source = r#"
enum State{Idle,Ready,Done}
enum Other{Idle,Ready,Done}
#[verified] #[total] fn main()->u64 ensures{result==42} {
 let mut state:State=State::Ready;
 let before:State=state;
 state=State::Done;
 let separate:Other=Other::Idle;
 if before==State::Ready && state!=State::Idle && separate==Other::Idle {return 42;}
 return 0;
}
"#;
    let sealed = proof(source);
    let route = OwnO0Route::NominalSumCopy;
    let artifact = compile_experimental_own_o0(&sealed, route).unwrap();
    assert_eq!(artifact.route(), route);
    assert_eq!(artifact.full_return_word(), 42);
    assert!(
        artifact
            .copy_observation()
            .unwrap()
            .events
            .iter()
            .any(|a| matches!(a, CopyMachineEvent::Stage{rhs,..} if rhs==&[2]))
    );
    artifact.check_binding(&sealed, route).unwrap();
    assert!(artifact.check_binding(&proof(source), route).is_err());
    assert!(
        artifact
            .check_binding(&sealed, OwnO0Route::FixedCopy)
            .is_err()
    );
    let other = proof(&source.replace("Idle,Ready,Done", "Idle,Done,Ready"));
    assert!(artifact.check_binding(&other, route).is_err());
    let changed = compile_experimental_own_o0(&other, route).unwrap();
    assert_eq!(changed.full_return_word(), 42);
    assert_ne!(artifact.bytes(), changed.bytes());
}

// Actual normal library, not cfg(test) emitter. Bounded FixedCopy verification
// data is a separate return type without a path/publication API; the old
// generic producer continues refusing these aggregate proofs.
#[test]
fn normal_library_ordinary_aggregate_fixed_copy_register_and_stack32_model_only() {
    use rable_codegen::model_experimental_own_o0_fixed_copy;
    use rable_semantics::OrdinaryCopyEvent;
    let route = OwnO0Route::FixedCopy;
    let source = r#"
#[verified] #[total] fn relay(a:[u64;2])->[u64;2] ensures{result[1]==a[1]}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==298}{let a:[u64;2]=[7,298];let b:[u64;2]=relay(a);return b[1];}
"#;
    let first = proof(source);
    let second = proof(&source.replace("[7,298]", "[8,298]"));
    let a = model_experimental_own_o0_fixed_copy(&first).unwrap();
    let b = model_experimental_own_o0_fixed_copy(&second).unwrap();
    assert_ne!(a.bytes(), b.bytes());
    for (p, model) in [(&first, &a), (&second, &b)] {
        assert_eq!(model.route(), route);
        assert_eq!(model.full_return_word(), 298);
        assert_eq!(model.modeled_exit_status(), 42);
        assert!(model.copy_observation().is_none());
        let actual = model.ordinary_aggregate_observation().unwrap();
        assert_eq!(actual.elf.exit_arg, 298);
        assert_eq!(actual.depth, 2);
        assert_eq!(
            actual
                .events
                .iter()
                .filter(|e| matches!(e, OrdinaryCopyEvent::HiddenStore { .. }))
                .count(),
            2
        );
        assert!(model.ordinary_aggregate_stack_words().unwrap().is_empty());
        model.check_binding(p).unwrap();
        assert!(matches!(
            compile_experimental_own_o0(p, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    assert!(a.check_binding(&second).is_err());
    assert!(a.check_binding(&proof(source)).is_err());
    assert!(matches!(
        compile_experimental_own_o0(&first, OwnO0Route::WideDirect),
        Err(OwnO0Error::RouteRejected(_))
    ));

    let source = r#"
struct ResultPair{left:u64,right:u64}
#[verified] #[total] fn relay(a:[u64;16],b:[u64;15])->ResultPair ensures{result.left==a[15] && result.right==b[14]}{let x:u64=a[15];let y:u64=b[14];return new ResultPair{left:x,right:y};}
#[verified] #[total] fn main()->u64 ensures{result==298}{let a:[u64;16]=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,298];let b:[u64;15]=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,17];let first:ResultPair=relay(a,b);let second:ResultPair=relay(a,b);return second.left;}
"#;
    let first = proof(source);
    let second = proof(&source.replacen("[0,1,2,3", "[19,1,2,3", 1));
    let a = model_experimental_own_o0_fixed_copy(&first).unwrap();
    let b = model_experimental_own_o0_fixed_copy(&second).unwrap();
    assert_ne!(a.bytes(), b.bytes());
    for (p, model) in [(&first, &a), (&second, &b)] {
        assert_eq!(model.full_return_word(), 298);
        let actual = model.ordinary_aggregate_observation().unwrap();
        assert_eq!(actual.elf.exit_arg, 298);
        assert_eq!(
            actual
                .events
                .iter()
                .filter(|e| matches!(e, OrdinaryCopyEvent::HiddenStore { .. }))
                .count(),
            4
        );
        let traffic = model.ordinary_aggregate_stack_words().unwrap();
        assert_eq!(traffic.len(), 104);
        assert_eq!(traffic.iter().filter(|w| w.ingress).count(), 52);
        let (chunks, rest) = traffic.as_chunks::<26>();
        assert!(rest.is_empty());
        for chunk in chunks {
            assert!(chunk.iter().map(|w| w.ordinal).eq(6..32));
        }
        model.check_binding(p).unwrap();
        assert!(matches!(
            compile_experimental_own_o0(p, route),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    assert!(a.check_binding(&second).is_err());
}

#[test]
fn normal_library_ordinary_fixed_copy_exact_classifier_refuses_unsupported_proofs() {
    use rable_codegen::model_experimental_own_o0_fixed_copy;
    let conditional = proof(
        r#"
#[verified] #[total] fn relay(a:[u64;2])->[u64;2] requires{a[0]==42} ensures{result[0]==a[0]}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==42}{let a:[u64;2]=[42,7];let b:[u64;2]=relay(a);return b[0];}
"#,
    );
    let scalar = proof(
        r#"
#[verified] #[total] fn relay(a:u64)->u64 ensures{result==a}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==42}{return relay(42);}
"#,
    );
    for p in [&conditional, &scalar] {
        assert!(matches!(
            model_experimental_own_o0_fixed_copy(p),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(matches!(
            compile_experimental_own_o0(p, OwnO0Route::FixedCopy),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    let plain = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==42}{let a:[u64;2]=[7,42];return a[1];}",
    );
    let original = compile_experimental_own_o0(&plain, OwnO0Route::FixedCopy).unwrap();
    let artifact = model_experimental_own_o0_fixed_copy(&plain).unwrap();
    assert_eq!(artifact.bytes(), original.bytes());
    artifact.check_binding(&plain).unwrap();
    assert_eq!(artifact.full_return_word(), 42);
    assert!(artifact.copy_observation().is_some());
    assert!(artifact.ordinary_aggregate_observation().is_none());
    assert!(artifact.ordinary_aggregate_stack_words().is_none());
}

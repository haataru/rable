//! Normal independent original scoped model API; no generated host, user
//! output, native token or publisher. Exact source-selected plan remains borrowed.
#![cfg(all(
    feature = "own-o0-scoped-original-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalScopedModelReport, OwnO0OriginalScopedOutcome,
    OwnO0ScopedObjectRoute::{self, ScopedLoan, ScopedPair},
    compile_experimental_own_original_scoped_linked_model,
    prepare_experimental_own_original_scoped_plan, validate_experimental_own_original_scoped_model,
};
use rable_logic::{
    ComposedByteCompletion, SequenceByteError, VerifiedSequenceModule,
    prepare_scoped_loan_byte_graph, verify_sequence_module,
};
use rable_semantics::ResourceFixtureAllocation as A;

fn proof(source: &str) -> VerifiedSequenceModule {
    let input =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&input).unwrap()
}

const SHARED: &str = r#"
#[verified] fn look(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==84}
{let values:Vec<u8>=vec_empty::<u8>();look(&values);vec_drop(values);return 84;}
"#;
const SHARED_PAIR: &str = r#"
#[verified] fn look(a:&Vec<u8>,b:&Vec<i16>) effects [Alloc] ensures{true}
{let n:u64=vec_len(a);let m:u64=vec_len(b);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==82}
{let a:Vec<u8>=vec_empty::<u8>();let b:Vec<i16>=vec_empty::<i16>();look(&a,&b);vec_drop(a);vec_drop(b);return 82;}
"#;
const REPEAT_REVERSE: &str = r#"
#[verified] fn append(a:&mut Vec<i16>,b:&Vec<u8>) effects [Alloc] ensures{true}
{let n:u64=vec_len(b);let room:bool=vec_try_reserve(a,1);if room{let pushed:bool=vec_try_push(a,-319);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==175}
{let mut a:Vec<i16>=vec_empty::<i16>();let b:Vec<u8>=vec_empty::<u8>();append(&mut a,&b);
let mut c:Vec<i16>=vec_empty::<i16>();let d:Vec<u8>=vec_empty::<u8>();append(&mut c,&d);
vec_drop(a);vec_drop(b);vec_drop(c);vec_drop(d);return 175;}
"#;
const EXCLUSIVE_PAIR: &str = r#"
#[verified] fn append(a:&mut Vec<i16>,b:&mut Vec<u8>) effects [Alloc] ensures{true}
{let room:bool=vec_try_reserve(a,1);if room{let pushed:bool=vec_try_push(a,-319);}else{}
let room2:bool=vec_try_reserve(b,1);if room2{let pushed2:bool=vec_try_push(b,121);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==151}
{let mut a:Vec<i16>=vec_empty::<i16>();let mut b:Vec<u8>=vec_empty::<u8>();append(&mut a,&mut b);
vec_drop(a);vec_drop(b);return 151;}
"#;
const NESTED: &str = r#"
#[verified] fn fill(v:&mut Vec<i16>) effects [Alloc] ensures{true}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let appended:bool=vec_try_push(v,-32759);} else {}
 return;
}
#[verified] fn inspect(v:&Vec<i16>) effects [Alloc] ensures{true}
{
 let first:i16=vec_at(v,0);
 let mut temporary:Vec<i16>=vec_empty::<i16>();
 fill(&mut temporary);
 let n:u64=vec_len(&temporary);
 vec_drop(temporary);return;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==47}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready{} else {vec_drop(peer);vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,32761);
 inspect(&values);
 fill(&mut values);
 let n:u64=vec_len(&values);
 vec_drop(values);vec_drop(peer);return 47;
}
"#;

fn check_report(
    report: &OwnO0OriginalScopedModelReport<'_>,
    route: OwnO0ScopedObjectRoute,
    k: usize,
    normal: u8,
) {
    assert_eq!(report.route(), route);
    assert_eq!(report.max_growth_responses(), k);
    assert_eq!(report.history_counts(), (1usize << k, (1usize << k) - 1));
    assert_eq!(report.normal_status(), normal);
    assert_eq!(
        report.runtime_correspondence_counts(),
        (8, 131, 16, 18, 520, 8)
    );
    let mut rows = report.histories().iter();
    for len in 0..=k {
        for mask in 0..(1usize << len) {
            let schedule = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect::<Vec<_>>();
            let row = rows.next().unwrap();
            assert_eq!(row.schedule(), schedule.as_slice());
            match (row.outcome(), &row.source_history().completion) {
                (
                    OwnO0OriginalScopedOutcome::Single(o),
                    ComposedByteCompletion::Returned(status),
                ) => {
                    assert_eq!(route, ScopedLoan);
                    assert_eq!(o.machine.elf.exit, *status);
                    assert_eq!(o.machine.elf.exit_arg, u64::from(*status));
                    assert_eq!(
                        o.machine.allocations_consumed + o.machine.unused_allocations,
                        len
                    );
                    assert!(row.source_history().live.is_empty());
                }
                (OwnO0OriginalScopedOutcome::Pair(o), ComposedByteCompletion::Returned(status)) => {
                    assert_eq!(route, ScopedPair);
                    assert_eq!(o.machine.elf.exit, *status);
                    assert_eq!(o.machine.elf.exit_arg, u64::from(*status));
                    assert_eq!(
                        o.machine.allocations_consumed + o.machine.unused_allocations,
                        len
                    );
                    assert!(row.source_history().live.is_empty());
                    assert_eq!(o.packets.len(), 2 * o.hidden_returns.len());
                    for packet in &o.packets {
                        assert_ne!(packet.binding.identities[0], packet.binding.identities[1]);
                    }
                }
                (
                    OwnO0OriginalScopedOutcome::Missing {
                        consumed,
                        diagnostic,
                    },
                    ComposedByteCompletion::Stopped {
                        error: SequenceByteError::MissingResponse,
                        ..
                    },
                ) => {
                    assert!(len < k);
                    assert_eq!(*consumed, len);
                    assert!(diagnostic.starts_with(
                        "resource fixture allocation schedule exhausted (inconclusive)"
                    ));
                    assert_eq!(row.source_history().responses_consumed, len);
                }
                _ => panic!("original complete or shorter history differs"),
            }
        }
    }
    assert!(rows.next().is_none());
}
fn exercise_source(source: &str, route: OwnO0ScopedObjectRoute, k: usize, normal: u8) {
    let verified = proof(source);
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let plan = prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    assert_eq!(plan.route(), route);
    let report = validate_experimental_own_original_scoped_model(&plan).unwrap();
    report.check_binding(&plan).unwrap();
    check_report(&report, route, k, normal);
    let data = compile_experimental_own_original_scoped_linked_model(&plan).unwrap();
    assert!(data.bytes().starts_with(b"\x7fELF"));
    assert_eq!(data.route(), route);
    data.check_binding(&plan).unwrap();
    check_report(data.report(), route, k, normal);
    assert_eq!(data.report().histories(), report.histories());
    let detached = prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    assert!(matches!(
        report.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        data.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
}

#[test]
fn normal_original_scoped_single_shared_nested_and_shorter_model_data_no_launch() {
    exercise_source(SHARED, ScopedLoan, 0, 84);
    exercise_source(NESTED, ScopedLoan, 3, 47);
}

#[test]
fn normal_original_scoped_pair_all_access_modes_and_shorter_model_data_no_launch() {
    let mixed = include_str!("fixtures/o0_typed_pair.rb")
        .replace("-123", "-119")
        .replace("42", "49");
    for (source, k, normal) in [
        (SHARED_PAIR, 0, 82),
        (REPEAT_REVERSE, 2, 175),
        (EXCLUSIVE_PAIR, 2, 151),
        (&mixed, 2, 49),
    ] {
        exercise_source(source, ScopedPair, k, normal);
    }
}

#[test]
fn normal_original_scoped_same_status_distinct_source_and_detached_plan_no_launch() {
    let changed = EXCLUSIVE_PAIR.replace("-319", "-313");
    let a = proof(EXCLUSIVE_PAIR);
    let b = proof(&changed);
    let ga = prepare_scoped_loan_byte_graph(&a).unwrap();
    let gb = prepare_scoped_loan_byte_graph(&b).unwrap();
    let pa = prepare_experimental_own_original_scoped_plan(&ga).unwrap();
    let pb = prepare_experimental_own_original_scoped_plan(&gb).unwrap();
    let ma = compile_experimental_own_original_scoped_linked_model(&pa).unwrap();
    let mb = compile_experimental_own_original_scoped_linked_model(&pb).unwrap();
    assert_eq!(ma.report().normal_status(), mb.report().normal_status());
    assert_ne!(ma.bytes(), mb.bytes());
    assert!(matches!(
        ma.check_binding(&pb),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        mb.check_binding(&pa),
        Err(OwnO0Error::BindingRejected(_))
    ));
    ma.check_binding(&pa).unwrap();
    mb.check_binding(&pb).unwrap();
}

#[test]
fn normal_original_scoped_active_and_dormant_mixed_alias_rejected_no_retry_no_launch() {
    let mixed = SHARED_PAIR
        .replace("#[verified] fn main", "#[verified] fn one(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}\n#[verified] fn main")
        .replace("look(&a,&b);", "look(&a,&b);one(&a);");
    let dormant = mixed.replace("one(&a);", "");
    for source in [&mixed, &dormant] {
        let v = proof(source);
        let g = prepare_scoped_loan_byte_graph(&v).unwrap();
        assert!(matches!(prepare_experimental_own_original_scoped_plan(&g),
            Err(OwnO0Error::RouteRejected(why)) if why.contains("homogeneous graph")));
    }
    let alias = SHARED_PAIR
        .replace("Vec<i16>", "Vec<u8>")
        .replace("vec_empty::<i16>()", "vec_empty::<u8>()")
        .replace("look(&a,&b)", "look(&a,&a)");
    assert!(
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&alias).unwrap()).is_err()
    );
}

#[cfg(feature = "own-o0-scoped-profile")]
#[test]
fn original_scoped_profile_uses_exact_mode_report_and_no_clobber_without_launch() {
    use std::{fs, os::unix::fs::PermissionsExt};
    let mixed = include_str!("fixtures/o0_typed_pair.rb")
        .replace("-123", "-119")
        .replace("42", "49");
    for (source, k, status) in [
        (SHARED, 0, 84),
        (NESTED, 3, 47),
        (SHARED_PAIR, 0, 82),
        (REPEAT_REVERSE, 2, 175),
        (EXCLUSIVE_PAIR, 2, 151),
        (&mixed, 2, 49),
    ] {
        let v = proof(source);
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("out");
        let report = rable_codegen::build_own_scoped_loan_profile(&v, &output).unwrap();
        assert_eq!(
            (
                report.modeled_histories,
                report.shorter_histories,
                report.max_growth_responses,
                report.modeled_normal_status
            ),
            (1usize << k, (1usize << k) - 1, k, status)
        );
        let bytes = fs::read(&output).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(
            fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(
            rable_codegen::build_own_scoped_loan_profile(&v, &output)
                .unwrap_err()
                .contains("output already exists")
        );
        assert_eq!(fs::read(&output).unwrap(), bytes);
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    }
}

#[cfg(feature = "own-o0-scoped-profile")]
#[test]
fn original_scoped_profile_rejects_stored_other_arity_and_destination_before_producer() {
    use std::{fs, os::unix::fs::symlink};
    let mixed = SHARED_PAIR
        .replace("#[verified] fn main", "#[verified] fn one(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}\n#[verified] fn main")
        .replace("look(&a,&b);", "look(&a,&b);one(&a);");
    let dormant = mixed.replace("one(&a);", "");
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    for source in [&mixed, &dormant] {
        let v = proof(source);
        let why = rable_codegen::build_own_scoped_loan_profile(&v, &output).unwrap_err();
        assert_eq!(
            why,
            "scoped-loan requires a homogeneous graph of direct one- or two-loan Unit helpers"
        );
        assert!(!output.exists());
    }
    let missing_parent = dir.path().join("missing/out");
    assert!(
        rable_codegen::build_own_scoped_loan_profile(&proof(&mixed), &missing_parent)
            .unwrap_err()
            .starts_with("output directory:")
    );
    symlink("missing", &output).unwrap();
    assert!(
        rable_codegen::build_own_scoped_loan_profile(&proof(&mixed), &output)
            .unwrap_err()
            .contains("output already exists")
    );
    assert_eq!(
        fs::read_link(&output).unwrap(),
        std::path::Path::new("missing")
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

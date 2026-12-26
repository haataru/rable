use rable_logic::file_prefix_rule::Reason;
use rable_logic::verify_file_prefix;
use rable_mir::file_prefix::{FilePrefixPlan, check_file_prefix_source};

const SOURCE: &str =
    include_str!("../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");

fn with_bound(limit: u64) -> String {
    let n = limit.to_string();
    SOURCE
        .replace(
            "vec_try_reserve(&mut main_bytes, 16)",
            &format!("vec_try_reserve(&mut main_bytes, {n})"),
        )
        .replace("total < 16", &format!("total < {n}"))
        .replace("total <= 16", &format!("total <= {n}"))
        .replace(
            "proof_cap(&main_bytes) == 16",
            &format!("proof_cap(&main_bytes) == {n}"),
        )
        .replace("16 - total", &format!("{n} - total"))
        .replace("total == 16", &format!("total == {n}"))
}

#[test]
fn actual_parsed_source_is_bound_to_symbolic_proof_for_every_extent() {
    for limit in 0..=16 {
        let p = rable_syntax::parse(&with_bound(limit)).unwrap();
        let checked = check_file_prefix_source(&p).unwrap();
        checked.recheck().unwrap();
        let proof = verify_file_prefix(&checked).unwrap();
        assert_eq!(proof.plan(), &FilePrefixPlan::canonical(limit).unwrap());
        assert_eq!(proof.max_read_requests(), limit + 1);
        let possible = proof.possible_reasons();
        assert_eq!(possible.len(), if limit == 0 { 6 } else { 9 });
        assert!(!possible.contains(&Reason::PathPushDenied));
        assert!(!possible.contains(&Reason::InvalidPath));
        assert!(possible.contains(&Reason::ProbeEof));
        assert!(possible.contains(&Reason::ProbeData));
        assert!(possible.contains(&Reason::ProbeError));
        for reason in [
            Reason::MainReserveDenied,
            Reason::MainEof,
            Reason::MainError,
        ] {
            assert_eq!(possible.contains(&reason), limit != 0);
        }
    }
}

#[test]
fn changed_source_or_raw_graph_cannot_replace_the_checked_source_binding() {
    for (old, new) in [
        ("proof_file_prefix_outcome(result)", "true"),
        (
            "file_prefix_snapshot(&main_bytes)",
            "file_prefix_snapshot(&probe)",
        ),
        ("vec_drop(main_bytes);", "vec_drop(path);"),
        (
            "vec_try_push(&mut path, 105)",
            "vec_try_push(&mut path, 106)",
        ),
        (
            "return Result::<FilePrefix,u8>::Err(7);",
            "return Result::<FilePrefix,u8>::Err(0);",
        ),
    ] {
        assert!(SOURCE.contains(old));
        let p = rable_syntax::parse(&SOURCE.replace(old, new)).unwrap();
        assert!(check_file_prefix_source(&p).is_err());
    }
    let p = rable_syntax::parse(SOURCE).unwrap();
    let checked = check_file_prefix_source(&p).unwrap();
    let mut raw = checked.plan().clone();
    raw.path[0] = b'z';
    assert_ne!(&raw, checked.plan());
    let proof = verify_file_prefix(&checked).unwrap();
    assert_eq!(proof.plan(), &FilePrefixPlan::canonical(16).unwrap());
}

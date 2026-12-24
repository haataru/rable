//! Verify actual source and independently replay all eight abstract allocation
//! schedules. Near misses are source edits of that exact fixture.
use rable_logic::{ResourceProofError, verify_resource_program};
use rable_mir::resource_program::{ResourceProgram, lower_source};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_reference::{Completion, Fault, ReserveResponse, run};

const SOURCE: &str = include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");

fn schedules() -> impl Iterator<Item = [ReserveResponse; 3]> {
    (0..8).map(|bits| {
        [2, 1, 0].map(|i| {
            if bits & (1 << i) == 0 {
                ReserveResponse::Denied
            } else {
                ReserveResponse::Available
            }
        })
    })
}

fn lower(text: &str) -> ResourceProgram {
    lower_source(&rable_syntax::parse(text).expect("source parses")).expect("typed source")
}

#[test]
fn actual_journal_has_compositional_proof_and_all_eight_reference_schedules() {
    let program = lower(SOURCE);
    let proof = verify_resource_program(&program).expect("compositional proof of actual journal");
    assert_eq!(proof.program(), &program);
    assert_eq!(proof.bounds()[program.entry].peak_owners, 2);
    assert_eq!(proof.bounds()[program.entry].depth, 2);
    assert!(proof.proof_queries() > 0);
    for (i, schedule) in schedules().enumerate() {
        let report = run(proof.program(), &schedule, 65536).expect("independent typed replay");
        let expected = [20, 20, 20, 20, 21, 21, 22, 42][i];
        assert_eq!(report.completion, Completion::Returned(Value::U8(expected)));
        assert!(report.live.is_empty());
    }
}

fn replace_once(old: &str, new: &str) -> String {
    let source = SOURCE.replace("\r\n", "\n");
    assert_eq!(source.matches(old).count(), 1, "{old}");
    source.replace(old, new)
}

#[test]
fn all_sixteen_source_near_misses_fail_closed() {
    // Keep the cases aligned with tests/spec/resource-record-builder/variants.py.
    let cases = [
        (
            "identity-claims-fresh",
            "proof_same_owner(result, old(v))",
            "proof_fresh_owner(result)",
        ),
        (
            "identity-replaces-origin",
            "    return v;\n}\n\n#[verified]\nfn reserve_to",
            "    vec_drop(v);\n    let mut fresh: Vec<u8> = vec_empty::<u8>();\n    return fresh;\n}\n\n#[verified]\nfn reserve_to",
        ),
        (
            "identity-lies-about-length",
            "proof_len(result) == proof_len(old(v))",
            "proof_len(result) == proof_len(old(v)) + 1",
        ),
        (
            "reserve-failure-frame",
            "ensures { result || proof_cap(v) == proof_cap(old(v)) }",
            "ensures { result || proof_cap(v) == proof_cap(old(v)) + 1 }",
        ),
        (
            "push-claims-full-success",
            "result == (proof_len(old(v)) < proof_cap(old(v)))",
            "result == (proof_len(old(v)) <= proof_cap(old(v)))",
        ),
        (
            "push-wrong-byte",
            "return vec_try_push(v, byte);",
            "return vec_try_push(v, 0);",
        ),
        (
            "mutate-shared",
            "return vec_len(v);",
            "let changed: bool = vec_try_push(v, 0);\n    return vec_len(v);",
        ),
        (
            "consume-borrowed",
            "return vec_try_push(v, byte);",
            "vec_drop(v);\n    return false;",
        ),
        (
            "index-capacity-not-length",
            "requires { index < proof_len(v) }",
            "requires { index < proof_cap(v) }",
        ),
        (
            "use-moved-owner",
            "let before_len: u64 = inspect_len(&current);",
            "let before_len: u64 = inspect_len(&journal);",
        ),
        (
            "duplicate-owner",
            "let before_len: u64 = inspect_len(&current);",
            "let copied: Vec<u8> = current;\n    let before_len: u64 = inspect_len(&current);",
        ),
        (
            "missing-peer-drop",
            "        vec_drop(peer);\n        vec_drop(current);\n        if final_len",
            "        vec_drop(current);\n        if final_len",
        ),
        (
            "unsupported-capacity",
            "reserve_to(&mut current, 5)",
            "reserve_to(&mut current, 65)",
        ),
        ("ignore-growth-denial", "if grown {", "if true {"),
        ("wrong-peer-frame", "final_peer == 127", "final_peer == 126"),
        (
            "missing-resource-effect",
            "fn make_empty() -> Vec<u8> effects [Alloc]",
            "fn make_empty() -> Vec<u8>",
        ),
    ];
    let mut structural = 0;
    let mut unknown = 0;
    for (name, old, new) in cases {
        // A structurally legal mutation must reach its actual obligation,
        // not merely exhaust a solver budget. Seven also have a concrete
        // witness in this closed entry's finite schedule family.
        let expected = match name {
            "identity-lies-about-length" => {
                Some((1, "ensures[0]", Some((6, Fault::Postcondition))))
            }
            "reserve-failure-frame" => Some((2, "ensures[4]", Some((0, Fault::Postcondition)))),
            "push-claims-full-success" => Some((3, "ensures[0]", Some((6, Fault::Postcondition)))),
            "push-wrong-byte" => Some((3, "ensures[4]", Some((4, Fault::Postcondition)))),
            "index-capacity-not-length" => Some((5, "initialized resource index", None)),
            "unsupported-capacity" => Some((6, "requires[0]", Some((6, Fault::Precondition)))),
            "ignore-growth-denial" => Some((6, "ensures[0]", Some((6, Fault::Postcondition)))),
            "wrong-peer-frame" => Some((6, "ensures[0]", Some((7, Fault::Postcondition)))),
            _ => None,
        };
        let source = rable_syntax::parse(&replace_once(old, new)).expect("variant parses");
        let program = match lower_source(&source) {
            Ok(p) => p,
            Err(_) => {
                assert!(expected.is_none(), "unexpected structural refusal: {name}");
                structural += 1;
                continue;
            }
        };
        match verify_resource_program(&program) {
            Err(ResourceProofError::Structural(d)) => {
                assert!(expected.is_none(), "{name}: {d:?}");
                structural += 1;
            }
            Err(ResourceProofError::Unknown {
                function,
                obligation,
            }) => {
                let (expected_function, expected_obligation, witness) =
                    expected.unwrap_or_else(|| panic!("expected structural rejection: {name}"));
                assert_eq!(function, expected_function, "{name}");
                assert!(
                    obligation.contains(expected_obligation),
                    "{name}: {obligation}"
                );
                assert!(
                    obligation.contains("candidate countermodel"),
                    "{name}: {obligation}"
                );
                unknown += 1;
                if let Some((index, fault)) = witness {
                    let schedule = schedules().nth(index).unwrap();
                    let report = run(&program, &schedule, 65536).expect("typed variant checks");
                    assert_eq!(report.completion, Completion::Fault(fault), "{name}");
                } else {
                    // The stronger universal check fails even though this
                    // particular caller does not exercise the bad helper input.
                    for schedule in schedules() {
                        let report = run(&program, &schedule, 65536).unwrap();
                        assert!(
                            matches!(report.completion, Completion::Returned(_)),
                            "{name}"
                        );
                    }
                }
            }
            Ok(_) => panic!("unsound admission of {name}"),
        }
    }
    assert_eq!((structural, unknown), (8, 8));
}

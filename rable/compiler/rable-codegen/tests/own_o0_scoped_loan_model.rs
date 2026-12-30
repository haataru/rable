#![cfg(all(
    feature = "own-o0-scoped-loan-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
//! Normal dependency, no fixture equality or generated process.
use rable_codegen::{
    OwnO0Error, OwnO0ScopedLoanOutcome,
    OwnO0ScopedObjectRoute::{ScopedLoan, ScopedPair},
    compile_experimental_own_scoped_loan_linked, validate_experimental_own_scoped_loan_model,
};
use rable_logic::{
    ComposedByteCompletion, ComposedByteEvent, SequenceByteError, VerifiedSequenceModule,
    prepare_scoped_loan_byte_graph, prepare_scoped_loan_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence;
use rable_semantics::{ResourceFixtureAllocation as A, ScopedMachineAccess};

fn proof(source: &str) -> VerifiedSequenceModule {
    let input = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&input).unwrap()
}

const SIGNED: &str = r#"
#[verified] fn put_reading(v:&mut Vec<i16>) effects [Alloc] ensures{true}
{let space:bool=vec_try_reserve(v,1);if space{let pushed:bool=vec_try_push(v,-1234);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==147}
{let mut readings:Vec<i16>=vec_empty::<i16>();put_reading(&mut readings);let n:u64=vec_len(&readings);vec_drop(readings);return 147;}
"#;
const BYTE: &str = r#"
#[verified] fn put_byte(v:&mut Vec<u8>) effects [Alloc] ensures{true}
{let room:bool=vec_try_reserve(v,1);if room{let added:bool=vec_try_push(v,219);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==79}
{let mut data:Vec<u8>=vec_empty::<u8>();put_byte(&mut data);let data_size:u64=vec_len(&data);vec_drop(data);return 79;}
"#;

#[test]
fn exact_normal_direct_exclusive_nonfixture_sources_restore_owner_on_both_growth_outcomes() {
    for (source, status, expected) in [
        (SIGNED, 147, (-1234i16).to_le_bytes().to_vec()),
        (BYTE, 79, vec![219]),
    ] {
        let origin = proof(source);
        let graph = prepare_scoped_loan_byte_graph(&origin).unwrap();
        let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
        assert_eq!(
            (
                plan.frames().len(),
                plan.max_depth(),
                plan.max_activations(),
                plan.max_growth_responses()
            ),
            (2, 2, 2, 1)
        );
        let report = validate_experimental_own_scoped_loan_model(&plan, ScopedLoan).unwrap();
        assert_eq!(report.route(), ScopedLoan);
        assert_eq!(report.history_counts(), (2, 1));
        assert_eq!(
            report
                .checked_statuses()
                .iter()
                .copied()
                .collect::<Vec<_>>(),
            [status]
        );
        assert_eq!(
            report.runtime_correspondence_counts(),
            (8, 131, 16, 18, 520, 8)
        );
        assert!(report.check_binding(&plan, ScopedLoan).is_ok());
        let duplicate = prepare_scoped_loan_machine_layout(&graph).unwrap();
        assert!(matches!(
            report.check_binding(&duplicate, ScopedLoan),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(matches!(
            report.check_binding(&plan, ScopedPair),
            Err(OwnO0Error::BindingRejected(_))
        ));
        for history in report.histories() {
            match (history.schedule(), history.outcome()) {
                (
                    [],
                    OwnO0ScopedLoanOutcome::Incomplete {
                        consumed,
                        diagnostic,
                    },
                ) => {
                    assert_eq!(*consumed, 0);
                    assert!(diagnostic.starts_with(
                        "resource fixture allocation schedule exhausted (inconclusive)"
                    ));
                    assert!(matches!(
                        history.source_history().completion,
                        ComposedByteCompletion::Stopped {
                            error: SequenceByteError::MissingResponse,
                            ..
                        }
                    ));
                    assert!(
                        history
                            .source_history()
                            .steps
                            .iter()
                            .any(|s| matches!(s.event, ComposedByteEvent::LoanStart { .. }))
                    );
                    assert!(
                        !history
                            .source_history()
                            .steps
                            .iter()
                            .any(|s| matches!(s.event, ComposedByteEvent::LoanEnd { .. }))
                    );
                }
                ([choice], OwnO0ScopedLoanOutcome::Returned(actual)) => {
                    assert_eq!(actual.machine.elf.exit, status);
                    let [start, end] = actual.loans.as_slice() else {
                        panic!("exact direct loan edges expected")
                    };
                    assert!(start.edge.begin && !end.edge.begin);
                    assert_eq!(start.binding, end.binding);
                    assert_eq!(start.binding.helper.access, ScopedMachineAccess::Exclusive);
                    assert!(start.snapshot.bytes.is_empty());
                    assert_eq!(start.snapshot.capacity, 0);
                    let restored = if *choice == A::Available {
                        expected.as_slice()
                    } else {
                        &[]
                    };
                    assert_eq!(end.snapshot.bytes, restored);
                    assert_eq!(end.snapshot.capacity, restored.len() as u64);
                    assert_eq!(
                        history.source_history().completion,
                        ComposedByteCompletion::Returned(status)
                    );
                    assert!(history.source_history().live.is_empty());
                }
                _ => panic!("unexpected direct loan history"),
            }
        }
    }
}

#[test]
fn exact_normal_linked_direct_exclusive_same_status_distinct_source_and_restoration() {
    let first = proof(SIGNED);
    let second = proof(&SIGNED.replace("-1234", "-1235"));
    let graph_a = prepare_scoped_loan_byte_graph(&first).unwrap();
    let graph_b = prepare_scoped_loan_byte_graph(&second).unwrap();
    let plan_a = prepare_scoped_loan_machine_layout(&graph_a).unwrap();
    let plan_b = prepare_scoped_loan_machine_layout(&graph_b).unwrap();
    let a = compile_experimental_own_scoped_loan_linked(&plan_a, ScopedLoan).unwrap();
    let b = compile_experimental_own_scoped_loan_linked(&plan_b, ScopedLoan).unwrap();
    assert_eq!(a.report().checked_statuses(), b.report().checked_statuses());
    assert_ne!(a.bytes(), b.bytes());
    assert_eq!(a.route(), ScopedLoan);
    for (artifact, plan, expected) in [(&a, &plan_a, -1234i16), (&b, &plan_b, -1235i16)] {
        artifact.check_binding(plan, ScopedLoan).unwrap();
        let report = artifact.report();
        assert_eq!(report.history_counts(), (2, 1));
        assert_eq!(
            report.runtime_correspondence_counts(),
            (8, 131, 16, 18, 520, 8)
        );
        for history in report.histories() {
            match (history.schedule(), history.outcome()) {
                (
                    [],
                    OwnO0ScopedLoanOutcome::Incomplete {
                        consumed,
                        diagnostic,
                    },
                ) => {
                    assert_eq!(*consumed, 0);
                    assert!(diagnostic.starts_with(
                        "resource fixture allocation schedule exhausted (inconclusive)"
                    ));
                    assert!(matches!(
                        history.source_history().completion,
                        ComposedByteCompletion::Stopped {
                            error: SequenceByteError::MissingResponse,
                            ..
                        }
                    ));
                }
                ([choice], OwnO0ScopedLoanOutcome::Returned(actual)) => {
                    let [start, end] = actual.loans.as_slice() else {
                        panic!("expected direct restoration")
                    };
                    assert_eq!(start.binding, end.binding);
                    assert!(!end.edge.begin);
                    assert_eq!(actual.machine.elf.exit, 147);
                    assert_eq!(
                        end.snapshot.bytes,
                        if *choice == A::Available {
                            expected.to_le_bytes().to_vec()
                        } else {
                            vec![]
                        }
                    );
                }
                _ => panic!("unexpected exact history"),
            }
        }
    }
    assert!(matches!(
        a.check_binding(&plan_b, ScopedLoan),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        b.check_binding(&plan_a, ScopedLoan),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        a.check_binding(&plan_a, ScopedPair),
        Err(OwnO0Error::BindingRejected(_))
    ));
}

#[test]
fn exact_normal_direct_exclusive_rejects_other_route_shared_and_extra_growth() {
    let origin = proof(SIGNED);
    let graph = prepare_scoped_loan_byte_graph(&origin).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    assert!(matches!(
        validate_experimental_own_scoped_loan_model(&plan, ScopedPair),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_scoped_loan_linked(&plan, ScopedPair),
        Err(OwnO0Error::RouteRejected(_))
    ));
    // Valid, independently prepared shared loan: still outside this report.
    let shared = proof(
        r#"
#[verified] fn observe(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==83}
{let values:Vec<u8>=vec_empty::<u8>();observe(&values);vec_drop(values);return 83;}
"#,
    );
    let graph = prepare_scoped_loan_byte_graph(&shared).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    assert!(matches!(
        validate_experimental_own_scoped_loan_model(&plan, ScopedLoan),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_scoped_loan_linked(&plan, ScopedLoan),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let extra = proof(&SIGNED.replace(
        "let pushed:bool=vec_try_push(v,-1234);",
        "let more:bool=vec_try_reserve(v,2);if more{let pushed:bool=vec_try_push(v,-1234);}else{}",
    ));
    let graph = prepare_scoped_loan_byte_graph(&extra).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), 2);
    assert!(matches!(
        validate_experimental_own_scoped_loan_model(&plan, ScopedLoan),
        Err(OwnO0Error::RouteRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_scoped_loan_linked(&plan, ScopedLoan),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

//! Model-only fixed own O0 single/pair loan acceptance. Actual source roles,
//! call offsets and loan edge markers come from the retained ET_REL catalog;
//! source/model comparison and buffer runtime remain the established ones.
//! Default tests are model-only; the separate ignored gate is fixed-source
//! opt-in. No fallback, public route or arbitrary source intake.
use super::{
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_scoped_descriptor::{exhausted, pair, single},
    typed_text_loan_reloc::Candidate,
};
use crate::typed_sequence_kernel::{
    SCOPED_MODEL_SOURCE, compare_scoped_complete, compare_scoped_pair, compare_scoped_pair_prefix,
    compare_scoped_reference,
};
use rable_logic::{
    ComposedByteCompletion, SequenceByteError, evaluate_scoped_loan_byte_graph,
    prepare_scoped_loan_byte_graph, prepare_scoped_loan_machine_layout,
    prepare_scoped_pair_machine_layout, verify_sequence_module,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, model_closed_scoped_pair_elf, model_closed_scoped_typed_elf,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};
const SIMPLE: &str =
    include_str!("../../../../examples/closed-typed-sequence/scoped-loan-status.rb");
const PAIR: &str = include_str!("../../tests/fixtures/o0_typed_pair.rb");
const FUEL: u64 = 5_000_000;
#[path = "typed_scoped_fixed_image.rs"]
mod fixed;
use fixed::Image;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Case {
    Simple,
    Nested,
    Pair,
}
impl Case {
    fn normal(self) -> u8 {
        match self {
            Self::Simple => 173,
            Self::Nested | Self::Pair => 42,
        }
    }
    fn histories(self) -> usize {
        match self {
            Self::Simple => 3,
            Self::Nested => 15,
            Self::Pair => 7,
        }
    }
}
struct Ready {
    image: Image,
    case: Case,
    histories: usize,
}
type ResultOf<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 scoped model: {s}")
}
fn image(candidate: &Candidate<'_, '_>) -> ResultOf<Image> {
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)?;
    candidate.validate_fixed_runtime(&runtime)?;
    let image = Image::link(candidate.object(), &runtime)?;
    image.check()?;
    candidate.bind_linked_image(&image.bytes)?;
    Ok(image)
}
fn schedules(max: usize) -> impl Iterator<Item = (Vec<R>, Vec<A>)> {
    (0..=max).flat_map(|len| {
        (0..(1usize << len)).map(move |mask| {
            let choices = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let alloc = choices
                .iter()
                .map(|r| {
                    if *r == R::Denied {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect();
            (choices, alloc)
        })
    })
}
fn single_fixture(case: Case) -> Ready {
    let (source, expected_growth, simple) = match case {
        Case::Simple => (SIMPLE, 1, true),
        Case::Nested => (SCOPED_MODEL_SOURCE, 3, false),
        Case::Pair => unreachable!("pair requires separate model"),
    };
    // Only the two exact original fixed test sources are wired to this gate.
    assert!(matches!(
        (source == SIMPLE, source == SCOPED_MODEL_SOURCE, simple),
        (true, false, true) | (false, true, false)
    ));
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), expected_growth);
    let abi = TypedResourceAbi::new(TypedProfile::Loan(&plan)).unwrap();
    let candidate = Candidate::build(&abi).unwrap();
    let descriptor = single(&candidate, &plan).unwrap();
    let image = image(&candidate).unwrap();
    let mut count = 0;
    let mut normal = false;
    for (choices, alloc) in schedules(expected_growth) {
        let report = evaluate_scoped_loan_byte_graph(&graph, &choices);
        let reference = run_module(
            &module,
            &choices,
            rable_mir::owned_sequence::MAX_WORK as u64,
        )
        .unwrap();
        compare_scoped_reference(&graph, &report, &reference).unwrap();
        image.check().unwrap();
        let actual = model_closed_scoped_typed_elf(
            &image.bytes,
            FUEL,
            &descriptor.plan,
            &descriptor.helpers,
            &descriptor.edges,
            &alloc,
        );
        image.check().unwrap();
        match report.completion {
            ComposedByteCompletion::Returned(status) => {
                let expected = if simple {
                    173
                } else if choices[0] == R::Denied {
                    17
                } else {
                    42
                };
                assert_eq!(status, expected);
                assert_eq!(
                    reference.completion,
                    ModuleCompletion::Returned(Some(rable_mir::owned_sequence::Value::U8(status)))
                );
                let observed = actual.unwrap();
                compare_scoped_complete(&plan, &descriptor.plan, &report, &observed, status)
                    .unwrap();
                if choices.len() == expected_growth && choices.iter().all(|r| *r == R::Available) {
                    assert_eq!(status, case.normal());
                    normal = true;
                    assert!(!observed.loans.is_empty());
                    let mut wrong = observed.clone();
                    wrong.machine.elf.exit ^= 1;
                    assert!(
                        compare_scoped_complete(&plan, &descriptor.plan, &report, &wrong, status)
                            .is_err()
                    );
                }
            }
            ComposedByteCompletion::Stopped {
                error: SequenceByteError::MissingResponse,
                ..
            } => {
                assert!(matches!(
                    reference.completion,
                    ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                ));
                let why = actual.unwrap_err();
                assert!(exhausted(&why), "{why}");
            }
            other => panic!("unexpected single source completion {other:?}"),
        }
        count += 1;
    }
    assert_eq!(count, case.histories());
    assert!(normal);
    assert_eq!(count, (1usize << (expected_growth + 1)) - 1);
    println!(
        "own O0 scoped single: {count} matched complete/prefix histories; retained {} bytes",
        image.bytes.len()
    );
    Ready {
        image,
        case,
        histories: count,
    }
}
#[test]
fn own_o0_fixed_scoped_single_all_histories_model_only() {
    let _ = single_fixture(Case::Simple);
    let _ = single_fixture(Case::Nested);
}
fn pair_fixture() -> Ready {
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(PAIR).unwrap()).unwrap();
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
    assert!(prepare_scoped_loan_machine_layout(&graph).is_err());
    let plan = prepare_scoped_pair_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), 2);
    let abi = TypedResourceAbi::new(TypedProfile::Pair(&plan)).unwrap();
    let candidate = Candidate::build(&abi).unwrap();
    let descriptor = pair(&candidate, &plan).unwrap();
    let image = image(&candidate).unwrap();
    let mut count = 0;
    let mut normal = false;
    for (choices, alloc) in schedules(2) {
        let report = evaluate_scoped_loan_byte_graph(&graph, &choices);
        let reference = run_module(
            &module,
            &choices,
            rable_mir::owned_sequence::MAX_WORK as u64,
        )
        .unwrap();
        compare_scoped_reference(&graph, &report, &reference).unwrap();
        if choices.len() < 2 {
            compare_scoped_pair_prefix(&plan, &choices, &report).unwrap();
        }
        image.check().unwrap();
        let actual = model_closed_scoped_pair_elf(&image.bytes, FUEL, &descriptor, &alloc);
        image.check().unwrap();
        match report.completion {
            ComposedByteCompletion::Returned(status) => {
                assert_eq!(status, if choices[0] == R::Denied { 17 } else { 42 });
                assert_eq!(
                    reference.completion,
                    ModuleCompletion::Returned(Some(rable_mir::owned_sequence::Value::U8(status)))
                );
                let observed = actual.unwrap();
                compare_scoped_pair(&plan, &descriptor, &report, &observed, status).unwrap();
                if choices.len() == 2 && choices.iter().all(|r| *r == R::Available) {
                    assert_eq!(status, Case::Pair.normal());
                    normal = true;
                }
                if status == 42 {
                    assert_eq!(observed.packets.len(), 2);
                    assert_eq!(observed.hidden_returns.len(), 1);
                    let mut wrong = descriptor.clone();
                    let call = wrong
                        .frames
                        .iter_mut()
                        .flat_map(|f| f.calls.iter_mut())
                        .next()
                        .unwrap();
                    call.lenders.swap(0, 1);
                    image.check().unwrap();
                    assert!(
                        model_closed_scoped_pair_elf(&image.bytes, FUEL, &wrong, &alloc).is_err()
                    );
                    image.check().unwrap();
                    let start = &observed.packets[0];
                    let end = &observed.packets[1];
                    assert_eq!(start.binding, end.binding);
                    assert_eq!(
                        start.binding.identities,
                        observed.hidden_returns[0].identities
                    );
                    assert_eq!(start.snapshots[0], end.snapshots[0]);
                    if choices[1] == R::Available {
                        assert_eq!(end.snapshots[1].bytes, (-123i16).to_le_bytes());
                    } else {
                        assert_eq!(start.snapshots[1], end.snapshots[1]);
                    }
                }
            }
            ComposedByteCompletion::Stopped {
                error: SequenceByteError::MissingResponse,
                ..
            } => {
                assert!(matches!(
                    reference.completion,
                    ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                ));
                let why = actual.unwrap_err();
                assert!(exhausted(&why), "{why}");
            }
            other => panic!("unexpected pair source completion {other:?}"),
        }
        count += 1;
    }
    assert_eq!(count, Case::Pair.histories());
    assert!(normal);
    println!(
        "own O0 scoped pair: {count} matched complete/prefix histories; retained {} bytes",
        image.bytes.len()
    );
    Ready {
        image,
        case: Case::Pair,
        histories: count,
    }
}
#[test]
fn own_o0_fixed_scoped_pair_all_histories_model_only() {
    let _ = pair_fixture();
}

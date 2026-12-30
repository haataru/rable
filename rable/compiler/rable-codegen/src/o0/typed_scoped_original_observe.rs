//! Private original scoped-loan profile observation prerequisite. Not a
//! normal model API, immutable artifact, native gate or publisher. The old
//! direct-exclusive report remains separate. These checks use the actual
//! source-selected caller and one held image, not fixture-specific lowering.
use super::{
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_scoped_descriptor::{SingleDescriptor, exhausted, pair, single},
    typed_text_loan_reloc::Candidate,
    typed_vector_retained::{FUEL, Retained},
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_fixed_runtime, bind_startup},
};
use crate::scoped_loan_compare::{
    StoredLoanArity, classify_stored_loan_arity, compare_complete, compare_pair,
    compare_reference_graph, compare_shorter_prefix,
};
use rable_logic::{
    ComposedByteCompletion, ComposedByteReport, PreparedScopedLoanByteGraph,
    PreparedScopedLoanMachineLayout, PreparedScopedPairMachineLayout, SequenceByteError,
    VerifiedSequenceModule, evaluate_scoped_loan_byte_graph, prepare_scoped_loan_byte_graph,
    prepare_scoped_loan_machine_layout, prepare_scoped_pair_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence::{MAX_WORK, Value};
use rable_semantics::{
    PairMachineObservation, PairMachinePlan, ResourceFixtureAllocation as A,
    ScopedMachineObservation, model_closed_scoped_pair_elf, model_closed_scoped_typed_elf,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};

type ResultOf<T> = Result<T, String>;

enum Plan<'a> {
    Single(PreparedScopedLoanMachineLayout<'a>),
    Pair(PreparedScopedPairMachineLayout<'a>),
}
impl<'a> Plan<'a> {
    fn new(graph: &'a PreparedScopedLoanByteGraph<'a>) -> ResultOf<Self> {
        let plan = match classify_stored_loan_arity(graph) {
            StoredLoanArity::Single => Self::Single(
                prepare_scoped_loan_machine_layout(graph)
                    .map_err(|why| format!("scoped-loan machine preparation: {why:?}"))?,
            ),
            StoredLoanArity::Pair => Self::Pair(
                prepare_scoped_pair_machine_layout(graph)
                    .map_err(|why| format!("scoped-loan pair machine preparation: {why:?}"))?,
            ),
            StoredLoanArity::Unsupported => return Err(
                "scoped-loan requires a homogeneous graph of direct one- or two-loan Unit helpers"
                    .into(),
            ),
        };
        let (cap, events) = match &plan {
            Self::Single(p) => (p.capacity_limit(), p.event_bound()),
            Self::Pair(p) => (p.capacity_limit(), p.event_bound()),
        };
        if cap != 64 || graph.max_growth_responses() > 3 || events > 4096 {
            return Err("scoped-loan machine bounds differ".into());
        }
        Ok(plan)
    }
    fn profile(&self) -> TypedProfile<'_> {
        match self {
            Self::Single(p) => TypedProfile::Loan(p),
            Self::Pair(p) => TypedProfile::Pair(p),
        }
    }
    fn graph(&self) -> &PreparedScopedLoanByteGraph<'_> {
        match self {
            Self::Single(p) => p.graph(),
            Self::Pair(p) => p.graph(),
        }
    }
    fn arity(&self) -> StoredLoanArity {
        match self {
            Self::Single(_) => StoredLoanArity::Single,
            Self::Pair(_) => StoredLoanArity::Pair,
        }
    }
}
enum Descriptor {
    Single(Box<SingleDescriptor>),
    Pair(Box<PairMachinePlan>),
}

#[derive(Debug, Eq, PartialEq)]
enum Outcome {
    Single(Box<ScopedMachineObservation>),
    Pair(Box<PairMachineObservation>),
    // Source/reference prefix and precise exhaustion classification only.
    // The existing decoder does NOT export a partial machine owner trace.
    Missing { consumed: usize, diagnostic: String },
}
#[derive(Debug, Eq, PartialEq)]
struct History {
    schedule: Vec<A>,
    source: ComposedByteReport,
    outcome: Outcome,
}
#[derive(Debug, Eq, PartialEq)]
struct Report {
    arity: StoredLoanArity,
    full: usize,
    shorter: usize,
    normal: u8,
    runtime: RuntimeCorrespondence,
    rows: Vec<History>,
}

fn bind(
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    image: &[u8],
) -> ResultOf<RuntimeCorrespondence> {
    candidate.validate_fixed_runtime(runtime)?;
    candidate.bind_linked_image(image)?;
    bind_startup(image)?;
    bind_fixed_runtime(runtime, image)
}

fn observe(
    plan: &Plan<'_>,
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    image: &[u8],
    check: impl Fn() -> ResultOf<()>,
) -> ResultOf<Report> {
    // The descriptor validates exact candidate profile/proof identity and
    // captures actual ET_REL call/marker offsets, not source-only fake edges.
    let descriptor = match plan {
        Plan::Single(p) => Descriptor::Single(Box::new(single(candidate, p)?)),
        Plan::Pair(p) => Descriptor::Pair(Box::new(pair(candidate, p)?)),
    };
    check()?;
    let facts = bind(candidate, runtime, image)?;
    let graph = plan.graph();
    let k = graph.max_growth_responses();
    let mut rows = Vec::new();
    let mut full = 0;
    let mut shorter = 0;
    let mut normal = None;
    for len in 0..=k {
        for mask in 0..(1usize << len) {
            let logical = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let schedule = logical
                .iter()
                .map(|r| match r {
                    R::Denied => A::Denied,
                    R::Available => A::Available,
                })
                .collect::<Vec<_>>();
            let source = evaluate_scoped_loan_byte_graph(graph, &logical);
            let reference = run_module(graph.verified_module().module(), &logical, MAX_WORK as u64)
                .map_err(|why| format!("scoped-loan independent reference: {why:?}"))?;
            compare_reference_graph(graph, &source, &reference)?;
            if len < k {
                compare_shorter_prefix(graph, &logical, &source, k)?;
                shorter += 1;
            } else {
                full += 1;
            }
            check()?;
            // Observe the actual machine bytes for every original schedule.
            // A prior rejection never retries the other arity.
            let actual = match (plan, &descriptor) {
                (Plan::Single(p), Descriptor::Single(d)) => model_closed_scoped_typed_elf(
                    image, FUEL, &d.plan, &d.helpers, &d.edges, &schedule,
                )
                .and_then(|o| {
                    if let ComposedByteCompletion::Returned(status) = source.completion {
                        compare_complete(p, &d.plan, &source, &o, status)?;
                        if !o.loans.is_empty() {
                            let mut wrong = o.clone();
                            wrong.loans[0].binding.owner ^= 1;
                            if compare_complete(p, &d.plan, &source, &wrong, status).is_ok() {
                                return Err("altered single decoded owner accepted".into());
                            }
                        }
                    }
                    Ok(Outcome::Single(Box::new(o)))
                }),
                (Plan::Pair(p), Descriptor::Pair(d)) => {
                    model_closed_scoped_pair_elf(image, FUEL, d, &schedule).and_then(|o| {
                        if let ComposedByteCompletion::Returned(status) = source.completion {
                            compare_pair(p, d, &source, &o, status)?;
                            if !o.packets.is_empty() {
                                let mut wrong = o.clone();
                                wrong.packets[0].binding.identities.swap(0, 1);
                                if compare_pair(p, d, &source, &wrong, status).is_ok() {
                                    return Err(
                                        "altered pair ordered lender packet accepted".into()
                                    );
                                }
                            }
                            if !o.hidden_returns.is_empty() {
                                let mut wrong = o.clone();
                                wrong.hidden_returns[0].identities.swap(0, 1);
                                if compare_pair(p, d, &source, &wrong, status).is_ok() {
                                    return Err("altered pair hidden return order accepted".into());
                                }
                            }
                        }
                        Ok(Outcome::Pair(Box::new(o)))
                    })
                }
                _ => return Err("scoped-loan descriptor variant differs".into()),
            };
            check()?;
            let outcome = match source.completion {
                ComposedByteCompletion::Returned(status) => {
                    if source
                        .responses_consumed
                        .checked_add(source.unused_responses)
                        != Some(len)
                        || !source.live.is_empty()
                        || !reference.live.is_empty()
                        || reference.completion
                            != ModuleCompletion::Returned(Some(Value::U8(status)))
                    {
                        return Err("scoped-loan independent completion differs".into());
                    }
                    if len == k && mask == (1usize << k) - 1 && normal.replace(status).is_some() {
                        return Err("duplicate normal scoped-loan status".into());
                    }
                    actual?
                }
                ComposedByteCompletion::Stopped {
                    error: SequenceByteError::MissingResponse,
                    ..
                } => {
                    if len == k
                        || source.responses_consumed != len
                        || source.unused_responses != 0
                        || reference.completion
                            != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                    {
                        return Err("scoped-loan unexpected incomplete source history".into());
                    }
                    match actual {
                        Err(diagnostic) if exhausted(&diagnostic) => Outcome::Missing {
                            consumed: len,
                            diagnostic,
                        },
                        _ => return Err("scoped-loan wrong bounded exhaustion".into()),
                    }
                }
                _ => return Err("scoped-loan nonordinary source completion".into()),
            };
            rows.push(History {
                schedule,
                source,
                outcome,
            });
        }
    }
    check()?;
    if bind(candidate, runtime, image)? != facts
        || full != 1usize << k
        || shorter != (1usize << k) - 1
        || rows.len() != full + shorter
    {
        return Err("scoped-loan runtime or history coverage differs".into());
    }
    Ok(Report {
        arity: plan.arity(),
        full,
        shorter,
        normal: normal.ok_or("no scoped-loan normal result")?,
        runtime: facts,
        rows,
    })
}

// Challenge actual linked bytes independently of the readback equality:
// changing both copies must not bypass the source/caller, startup or
// measured plain runtime binder.
fn reject_mutated_linked_bytes(
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    bytes: &[u8],
) -> ResultOf<()> {
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    let offset = |raw: &[u8], name: &str| {
        let elf = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
        let symbol = elf
            .symbols()
            .find(|symbol| symbol.name() == Ok(name))
            .unwrap();
        let section = elf
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        usize::try_from(section.file_range().unwrap().0 + symbol.address() - section.address())
            .unwrap()
    };
    let state = {
        let elf = ElfFile64::<object_reader::Endianness>::parse(runtime).unwrap();
        elf.symbols()
            .find(|symbol| symbol.kind() == SymbolKind::Data && symbol.is_definition())
            .unwrap()
            .name()
            .unwrap()
            .to_owned()
    };
    let mut wrong = bytes.to_vec();
    for at in [
        offset(bytes, "rable_main"),
        offset(bytes, "_start") + 1,
        offset(bytes, "rable_buffer_write"),
        offset(bytes, &state) + 512,
    ] {
        wrong[at] ^= 1;
        if bind(candidate, runtime, &wrong).is_ok() {
            return Err(
                "paired mutated original linked caller/startup/runtime bytes accepted".into(),
            );
        }
        wrong[at] ^= 1;
    }
    Ok(())
}

fn retained_observation(verified: &VerifiedSequenceModule) -> ResultOf<Report> {
    let graph = prepare_scoped_loan_byte_graph(verified)
        .map_err(|why| format!("scoped-loan byte graph: {why:?}"))?;
    let plan = Plan::new(&graph)?;
    let abi = TypedResourceAbi::new(plan.profile())?;
    let candidate = Candidate::build(&abi)?;
    candidate.check(&abi)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)?;
    candidate.validate_fixed_runtime(&runtime)?;
    let held = Retained::link(candidate.object(), &runtime)?;
    let first = observe(&plan, &candidate, &runtime, &held.bytes, || held.check())?;
    let (bytes, readback) = held.readback_and_close_scoped()?;
    reject_mutated_linked_bytes(&candidate, &runtime, &bytes)?;
    // Private model-only replay after checked cleanup, no second link.
    let replay = observe(&plan, &candidate, &runtime, &bytes, || {
        if bytes != readback {
            return Err("retained exact image readback differs".into());
        }
        Ok(())
    })?;
    if first != replay {
        return Err("original same-image scoped-loan replay differs".into());
    }
    Ok(first)
}

fn proof(source: &str) -> VerifiedSequenceModule {
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&module).unwrap()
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

fn assert_report(source: &str, arity: StoredLoanArity, k: usize, normal: u8) -> Report {
    let verified = proof(source);
    let r = retained_observation(&verified).unwrap();
    assert_eq!(r.arity, arity);
    assert_eq!(
        (r.full, r.shorter, r.normal),
        (1usize << k, (1usize << k) - 1, normal)
    );
    assert_eq!(
        r.runtime,
        RuntimeCorrespondence {
            functions: 8,
            relative: 131,
            absolute: 16,
            signed_absolute: 18,
            state_bytes: 520,
            unwind_relocations: 8
        }
    );
    r
}

#[test]
fn original_single_shared_nested_and_shorter_histories_same_image_no_launch() {
    let shared = assert_report(SHARED, StoredLoanArity::Single, 0, 84);
    let Outcome::Single(o) = &shared.rows[0].outcome else {
        panic!("shared loan absent")
    };
    assert_eq!(o.loans.len(), 2);
    assert_eq!(o.loans[0].binding, o.loans[1].binding);
    let nested = crate::typed_sequence_kernel::SCOPED_MODEL_SOURCE
        .replace("-32768", "-32761")
        .replace("32767", "32763")
        .replace("42", "45");
    let r = assert_report(&nested, StoredLoanArity::Single, 3, 45);
    assert!(
        r.rows
            .iter()
            .any(|row| row.schedule.len() < 3 && matches!(row.outcome, Outcome::Single(_)))
    );
    assert!(
        r.rows
            .iter()
            .any(|row| matches!(row.outcome, Outcome::Missing { .. }))
    );
    let Outcome::Single(o) = &r.rows.last().unwrap().outcome else {
        panic!("nested loan absent")
    };
    assert!(o.loans.len() >= 6);
}

#[test]
fn original_pair_shared_reverse_exclusive_and_shorter_histories_same_image_no_launch() {
    let mixed = include_str!("../../tests/fixtures/o0_typed_pair.rb")
        .replace("-123", "-121")
        .replace("42", "46");
    for (source, k, normal) in [
        (SHARED_PAIR, 0, 82),
        (REPEAT_REVERSE, 2, 175),
        (EXCLUSIVE_PAIR, 2, 151),
        (&mixed, 2, 46),
    ] {
        let r = assert_report(source, StoredLoanArity::Pair, k, normal);
        let Outcome::Pair(o) = &r.rows.last().unwrap().outcome else {
            panic!("pair loan absent")
        };
        assert_eq!(o.packets.len(), 2 * o.hidden_returns.len());
        assert!(!o.hidden_returns.is_empty());
        for packet in &o.packets {
            assert_ne!(packet.binding.identities[0], packet.binding.identities[1]);
        }
    }
}

#[test]
fn original_observer_preserves_narrow_a1fb_direct_exclusive_artifact_no_launch() {
    use super::{
        experimental_scoped::OwnO0ScopedObjectRoute,
        typed_scoped_model::{OwnO0ScopedLoanOutcome, compile_experimental_own_scoped_loan_linked},
    };
    let source = include_str!("../../../../examples/closed-typed-sequence/scoped-loan-status.rb")
        .replace("-321", "-317")
        .replace("173", "159");
    let verified = proof(&source);
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    let detached = prepare_scoped_loan_machine_layout(&graph).unwrap();
    let route = OwnO0ScopedObjectRoute::ScopedLoan;
    let narrow = compile_experimental_own_scoped_loan_linked(&plan, route).unwrap();
    assert!(narrow.check_binding(&detached, route).is_err());
    let original = retained_observation(&verified).unwrap();
    assert_eq!(
        (original.full, original.shorter, original.normal),
        (2, 1, 159)
    );
    assert_eq!(narrow.report().history_counts(), (2, 1));
    assert_eq!(original.rows.len(), narrow.report().histories().len());
    for (row, old) in original.rows.iter().zip(narrow.report().histories()) {
        assert_eq!(row.schedule.as_slice(), old.schedule());
        assert_eq!(&row.source, old.source_history());
        match (&row.outcome, old.outcome()) {
            (Outcome::Single(actual), OwnO0ScopedLoanOutcome::Returned(expected)) => {
                assert_eq!(actual, expected)
            }
            (
                Outcome::Missing {
                    consumed,
                    diagnostic,
                },
                OwnO0ScopedLoanOutcome::Incomplete {
                    consumed: old_count,
                    diagnostic: old_diagnostic,
                },
            ) => {
                assert_eq!((consumed, diagnostic), (old_count, old_diagnostic));
            }
            _ => panic!("narrow a1fb and original observer evidence differ"),
        }
    }
}
#[test]
fn original_mixed_stored_arity_alias_and_detached_descriptor_refuse_no_link() {
    let mixed = SHARED_PAIR
        .replace("#[verified] fn main", "#[verified] fn one(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}\n#[verified] fn main")
        .replace("look(&a,&b);", "look(&a,&b);one(&a);");
    // Dormant stored helper signatures participate as well. A classifier
    // driven by only the executed call history would incorrectly select Pair.
    let dormant = mixed.replace("one(&a);", "");
    for source in [&mixed, &dormant] {
        let verified = proof(source);
        let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
        assert_eq!(
            classify_stored_loan_arity(&graph),
            StoredLoanArity::Unsupported
        );
        assert!(matches!(Plan::new(&graph), Err(why) if why.contains("homogeneous graph")));
    }
    let alias = SHARED_PAIR
        .replace("Vec<i16>", "Vec<u8>")
        .replace("vec_empty::<i16>()", "vec_empty::<u8>()")
        .replace("look(&a,&b)", "look(&a,&a)");
    assert!(
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&alias).unwrap()).is_err()
    );
    let verified = proof(SHARED_PAIR);
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let original = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let detached = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let abi = TypedResourceAbi::new(TypedProfile::Pair(&original)).unwrap();
    let candidate = Candidate::build(&abi).unwrap();
    assert!(pair(&candidate, &detached).is_err());
    assert!(prepare_scoped_loan_machine_layout(&graph).is_err());
}

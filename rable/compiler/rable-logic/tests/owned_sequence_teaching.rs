use rable_logic::{
    OwnedSequenceProofError, SequenceGrowthDecision, SequenceGrowthOutcome,
    SequenceNormalObservation, SequenceSite, verify_owned_sequence,
};
use rable_mir::{
    LocalId, Ty,
    owned_sequence::{self as ir, SequenceProgram, Value},
};
use rable_semantics::{
    owned_sequence_reference::{
        self as model, Completion, Event, Identity, Incomplete, Report, Snapshot, TypedValue,
    },
    resource_reference::ReserveResponse as R,
};
use std::collections::{BTreeMap, BTreeSet};

const RECORD: &str =
    include_str!("../../../tests/spec/owned-sequence-examples/record_samples.rb.txt");
const SCALAR: &str =
    include_str!("../../../tests/spec/owned-sequence-examples/signed_scalar.rb.txt");
const MIXED: &str =
    include_str!("../../../tests/spec/owned-sequence-examples/mixed_lengths.rb.txt");
const ZERO: &str =
    include_str!("../../../tests/spec/owned-sequence-examples/zero_width_value.rb.txt");
const TRACE: &str = include_str!("../../../tests/spec/owned-sequence-examples/reference.trace");
const VARIANTS: &str = include_str!("../../../tests/spec/owned-sequence-examples/variants.tsv");
const SCALAR_UPDATE: &str =
    include_str!("../../../tests/spec/owned-sequence-pop-replace/scalar_update.rb.txt");
const RECORD_UPDATE: &str =
    include_str!("../../../tests/spec/owned-sequence-pop-replace/record_update.rb.txt");
const ZERO_UPDATE: &str =
    include_str!("../../../tests/spec/owned-sequence-pop-replace/zero_width_update.rb.txt");
const UPDATE_TRACE: &str =
    include_str!("../../../tests/spec/owned-sequence-pop-replace/reference.trace");

fn source(case: &str) -> &'static str {
    match case {
        "record_samples" => RECORD,
        "signed_scalar" => SCALAR,
        "mixed_lengths" => MIXED,
        "zero_width_value" => ZERO,
        "scalar_update" => SCALAR_UPDATE,
        "record_update" => RECORD_UPDATE,
        "zero_width_update" => ZERO_UPDATE,
        _ => panic!("unknown teaching case {case}"),
    }
}

fn lower(source: &str) -> (SequenceProgram, Vec<Option<Value>>) {
    ir::lower_source(&rable_syntax::parse(source).expect("teaching syntax"))
        .unwrap_or_else(|d| panic!("teaching source failed to lower: {d:?}"))
}

fn shape_label(ty: &Ty) -> &'static str {
    match ty {
        Ty::I16 => "i16",
        Ty::U16 => "u16",
        Ty::U64 => "u64",
        Ty::Bool => "bool",
        Ty::Array(element, 0) if **element == Ty::U8 => "empty_u8",
        Ty::Record { name, fields } => {
            assert!(name.contains("Sample"));
            assert_eq!(
                fields,
                &[
                    ("tick".into(), Ty::U64),
                    ("reading".into(), Ty::I16),
                    ("tags".into(), Ty::Array(Box::new(Ty::U8), 2)),
                ]
            );
            "sample"
        }
        other => panic!("unexpected teaching shape {other:?}"),
    }
}

fn encode(p: &SequenceProgram, shape: usize, value: &Value) -> String {
    ir::validate_value(&p.shapes[shape], value).unwrap();
    let label = shape_label(&p.shapes[shape]);
    match value {
        Value::I16(n) => format!("{label}({n})"),
        Value::U16(n) => format!("{label}({n})"),
        Value::U64(n) => format!("{label}({n})"),
        Value::Bool(v) => format!("b{}", u8::from(*v)),
        Value::Array(values) => {
            assert_eq!(label, "empty_u8");
            assert!(values.is_empty());
            "a()".into()
        }
        Value::Record { fields, .. } => {
            let [Value::U64(tick), Value::I16(reading), Value::Array(tags)] = fields.as_slice()
            else {
                panic!("unexpected record shape {fields:?}")
            };
            let [Value::U8(a), Value::U8(b)] = tags.as_slice() else {
                panic!("unexpected tag array {tags:?}")
            };
            format!("s({tick},{reading},{a},{b})")
        }
        other => panic!("unexpected teaching value {other:?}"),
    }
}

fn typed(p: &SequenceProgram, value: &TypedValue) -> String {
    encode(p, value.shape, &value.value)
}

fn snapshot(
    p: &SequenceProgram,
    s: &Snapshot,
    names: &BTreeMap<LocalId, &str>,
    ids: &BTreeMap<Identity, usize>,
) -> String {
    let name = names[&s.local];
    let id = ids[&s.id];
    let label = shape_label(&p.shapes[s.shape]);
    let items = s
        .initialized
        .iter()
        .map(|v| encode(p, s.shape, v))
        .collect::<Vec<_>>()
        .join(";");
    format!("{name}@{id}:{label}:{}:[{items}]", s.capacity)
}

fn yes(b: bool) -> String {
    format!("b{}", u8::from(b))
}

fn bits(responses: &[R]) -> String {
    responses
        .iter()
        .map(|r| match r {
            R::Available => 'A',
            R::Denied => 'D',
        })
        .collect()
}

// The independent interpreter's demand tree determines the schedules,
// not the proof's observations or the expected trace. Missing response
// is the only incomplete outcome that opens a new edge.
fn reference_leaves(p: &SequenceProgram) -> Vec<(Vec<R>, Report)> {
    let mut pending = vec![vec![]];
    let mut leaves = Vec::new();
    while let Some(schedule) = pending.pop() {
        let report = model::run(p, &schedule, 100_000).unwrap();
        assert_eq!(report.reserves_consumed, schedule.len());
        match report.completion {
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                assert!(schedule.len() < 3, "unexpected teaching demand");
                for decision in [R::Available, R::Denied] {
                    let mut next = schedule.clone();
                    next.push(decision);
                    pending.push(next);
                }
            }
            Completion::Returned(_) => {
                assert!(report.live.is_empty());
                leaves.push((schedule, report));
            }
            ref other => panic!("non-normal teaching result: {other:?}"),
        }
    }
    leaves
}

fn reference_observation(p: &SequenceProgram, report: &Report) -> SequenceNormalObservation {
    let Completion::Returned(ref returned) = report.completion else {
        panic!("normal leaf")
    };
    let Event::Return(Some(last)) = &report.steps.last().unwrap().event else {
        panic!("missing typed returned value")
    };
    assert_eq!(Some(last.shape), p.result);
    assert_eq!(Some(&last.value), returned.as_ref());
    let growth = report
        .steps
        .iter()
        .filter_map(|step| {
            let Event::Reserve {
                response: Some(r), ..
            } = step.event
            else {
                return None;
            };
            Some(SequenceGrowthDecision {
                site: SequenceSite {
                    block: step.block,
                    op: step.op,
                },
                outcome: match r {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            })
        })
        .collect();
    SequenceNormalObservation {
        growth,
        return_value: returned.clone(),
    }
}

// Project the actual independent model events into the separate Python
// oracle's fixture-specific format. Opaque identities are normalized by
// creation order and local roles named by the source's creation/move
// sites. All actual live peers and all initialized values are retained.
fn normalized(case: &str, p: &SequenceProgram, schedule: &[R], report: &Report) -> Vec<String> {
    let mut names = BTreeMap::<LocalId, &str>::new();
    let mut ids = BTreeMap::<Identity, usize>::new();
    let mut retired = BTreeSet::new();
    let mut rows = Vec::new();
    let mut returned = None;
    let mut overwritten_copy = 0;
    for step in &report.steps {
        let (op, owner, detail, result) = match &step.event {
            Event::Copy { value, .. } => {
                if case == "record_samples" && typed(p, value) == "s(88,-1,9,9)" {
                    overwritten_copy += 1;
                    assert_eq!(step.live.len(), 1);
                    assert_eq!(
                        snapshot(p, &step.live[0], &names, &ids),
                        "samples@1:sample:2:[s(7,-32768,1,255);s(9,32767,255,0)]"
                    );
                }
                continue;
            }
            Event::Empty { owner } => {
                let name = match (case, ids.len()) {
                    ("record_samples", 0) => "samples",
                    ("mixed_lengths", 1) => "flags",
                    ("scalar_update" | "record_update" | "zero_width_update", 0) => "v",
                    (_, 0) => "values",
                    other => panic!("unexpected creation {other:?}"),
                };
                assert!(names.insert(*owner, name).is_none());
                let created = step.live.iter().find(|s| s.local == *owner).unwrap();
                let id = ids.len() + 1;
                assert!(ids.insert(created.id, id).is_none());
                assert_eq!(created.capacity, 0);
                assert!(created.initialized.is_empty());
                (
                    "empty",
                    name,
                    shape_label(&p.shapes[created.shape]).into(),
                    "-".into(),
                )
            }
            Event::Reserve {
                owner,
                target,
                response,
                success,
            } => {
                let answer = match response {
                    Some(R::Available) => "A",
                    Some(R::Denied) => "D",
                    None => "-",
                };
                (
                    "reserve",
                    names[owner],
                    format!("{target},{answer}"),
                    yes(*success),
                )
            }
            Event::Push {
                owner,
                value,
                success,
            } => ("push", names[owner], typed(p, value), yes(*success)),
            Event::At {
                owner,
                index,
                value,
                ..
            } => ("at", names[owner], index.to_string(), typed(p, value)),
            Event::Len { owner, length, .. } => {
                ("len", names[owner], "-".into(), format!("u64({length})"))
            }
            Event::Move { source, dest, id } => {
                assert!(names.insert(*dest, "moved").is_none());
                let moved = step.live.iter().find(|s| s.local == *dest).unwrap();
                assert_eq!(moved.id, *id);
                assert!(step.live.iter().all(|s| s.local != *source));
                ("move", names[source], "moved".into(), ids[id].to_string())
            }
            Event::Drop { retired: old } => {
                assert!(retired.insert(ids[&old.id]));
                assert!(step.live.iter().all(|s| s.id != old.id));
                (
                    "drop",
                    names[&old.local],
                    "-".into(),
                    snapshot(p, old, &names, &ids),
                )
            }
            Event::TryPop { owner, dest, old } => {
                assert_eq!(step.op, None);
                assert!(
                    matches!(p.blocks[step.block].exit, ir::Exit::TryPop {owner: actual, dest: target, ..} if actual == *owner && target == *dest)
                );
                let result = old
                    .as_ref()
                    .map(|value| format!("some({})", typed(p, value)))
                    .unwrap_or_else(|| "none".into());
                ("pop", names[owner], "-".into(), result)
            }
            Event::TryReplace {
                owner,
                index,
                value,
                dest,
                old,
            } => {
                assert_eq!(step.op, None);
                assert!(
                    matches!(p.blocks[step.block].exit, ir::Exit::TryReplace {owner: actual, dest: target, ..} if actual == *owner && target == *dest)
                );
                let result = old
                    .as_ref()
                    .map(|value| format!("some({})", typed(p, value)))
                    .unwrap_or_else(|| "none".into());
                (
                    "replace",
                    names[owner],
                    format!("{index},{}", typed(p, value)),
                    result,
                )
            }
            Event::Return(Some(value)) => {
                let value = typed(p, value);
                assert!(returned.replace(value.clone()).is_none());
                ("return", "-", "-".into(), value)
            }
            other => panic!("unexpected teaching event {other:?}"),
        };
        let mut live = step
            .live
            .iter()
            .map(|s| snapshot(p, s, &names, &ids))
            .collect::<Vec<_>>();
        live.sort();
        let live = if live.is_empty() {
            "-".into()
        } else {
            live.join(",")
        };
        rows.push(format!("E|{op}|{owner}|{detail}|{result}|{live}"));
    }
    assert_eq!(retired, (1..=ids.len()).collect());
    assert_eq!(
        overwritten_copy,
        usize::from(case == "record_samples" && schedule[0] == R::Available)
    );
    let returned = returned.expect("ordinary returned value");
    let retired = retired
        .iter()
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(",");
    rows.insert(
        0,
        format!(
            "S|{case}|{}|{returned}|{}|{}|{}|{retired}",
            bits(schedule),
            report.reserves_consumed,
            report.peak_owners,
            report.peak_cells
        ),
    );
    rows
}

fn compare_teaching_cases(trace: &str, cases: &[&str], expected_counts: (usize, usize)) {
    let lines = trace.lines().collect::<Vec<_>>();
    let mut expected = BTreeMap::new();
    for group in lines.split(|line| *line == "X").filter(|g| !g.is_empty()) {
        let fields = group[0].split('|').collect::<Vec<_>>();
        assert_eq!(fields[0], "S");
        assert!(
            expected
                .insert((fields[1].to_owned(), fields[2].to_owned()), group)
                .is_none()
        );
    }
    let mut schedules = 0;
    let mut steps = 0;
    for &case in cases {
        let (p, allowed) = lower(source(case));
        let proof = verify_owned_sequence(&p, &allowed).unwrap_or_else(|e| panic!("{case}: {e:?}"));
        assert_eq!(proof.program(), &p);
        assert_eq!(proof.allowed_returns(), allowed);
        // These particular teaching contracts enumerate the exact return
        // set, which is stronger than merely permitting every outcome.
        assert_eq!(proof.observed_returns().len(), allowed.len());
        assert!(allowed.iter().all(|v| proof.observed_returns().contains(v)));
        let reports = reference_leaves(&p);
        assert_eq!(reports.len(), proof.normal_paths());
        let mut observations = proof.observations().to_vec();
        for (schedule, report) in reports {
            let row = reference_observation(&p, &report);
            let index = observations
                .iter()
                .position(|o| o == &row)
                .expect("proof/reference exact row");
            observations.swap_remove(index);
            assert!(report.peak_owners <= proof.bounds().peak_owners);
            assert!(report.peak_cells <= proof.bounds().peak_cells as u64);
            let actual = normalized(case, &p, &schedule, &report);
            let schedule = bits(&schedule);
            let oracle = expected
                .remove(&(case.to_owned(), schedule.clone()))
                .expect("independent oracle row");
            assert_eq!(actual, oracle, "{case} {schedule}");
            schedules += 1;
            steps += actual.len() - 1;
        }
        assert!(observations.is_empty());
    }
    assert!(expected.is_empty());
    assert_eq!((schedules, steps), expected_counts);
}

#[test]
fn actual_teaching_sources_match_finite_proofs_and_all_independent_traces() {
    compare_teaching_cases(
        TRACE,
        &[
            "record_samples",
            "signed_scalar",
            "mixed_lengths",
            "zero_width_value",
        ],
        (11, 104),
    );
}

#[test]
fn conditional_teaching_sources_match_finite_proofs_and_old_value_traces() {
    compare_teaching_cases(
        UPDATE_TRACE,
        &["scalar_update", "record_update", "zero_width_update"],
        (6, 57),
    );
}

fn unescape(field: &str) -> String {
    if field == "~" {
        String::new()
    } else {
        field.replace("\\n", "\n")
    }
}

// The manifest is shared by the standalone Python fixture materializer
// and this ordinary Rust test. No Python process or generated test files
// are needed to exercise all negative cases in cargo test.
fn variants() -> Vec<(String, String, String)> {
    let mut current = None;
    let mut cases = Vec::new();
    for line in VARIANTS.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["C", name, fixture, expected] => {
                assert!(current.is_none());
                current = Some((
                    name.to_string(),
                    source(fixture).replace("\r\n", "\n"),
                    expected.to_string(),
                ));
            }
            ["R", old, new] => {
                let (name, source, _) = current.as_mut().unwrap();
                let old = unescape(old);
                assert_eq!(source.matches(&old).count(), 1, "{name}");
                *source = source.replace(&old, &unescape(new));
            }
            ["X"] => cases.push(current.take().unwrap()),
            _ => panic!("bad teaching mutation: {line}"),
        }
    }
    assert!(current.is_none());
    assert_eq!(cases.len(), 14);
    cases
}

#[test]
fn teaching_near_misses_fail_at_the_exact_typed_or_proof_boundary() {
    let mut typed_error = 0;
    let mut dynamic_error = 0;
    for (name, source, expected) in variants() {
        let ast = rable_syntax::parse(&source).unwrap_or_else(|d| panic!("{name} parse: {d:?}"));
        let lowered = ir::lower_source(&ast);
        if expected == "typed" {
            assert!(lowered.is_err(), "{name} unexpectedly lowered");
            typed_error += 1;
            continue;
        }
        let (p, allowed) = lowered.unwrap_or_else(|d| panic!("{name} should lower: {d:?}"));
        let error = verify_owned_sequence(&p, &allowed).unwrap_err();
        match name.as_str() {
            "record-incomplete-result" | "scalar-incomplete-result" => {
                let OwnedSequenceProofError::UnexpectedReturn { actual, .. } = error else {
                    panic!("{name}: {error:?}")
                };
                let expected = if name.starts_with("record") {
                    model::run(&p, &[R::Available, R::Available], 100_000).unwrap()
                } else {
                    model::run(&p, &[R::Denied], 100_000).unwrap()
                };
                assert_eq!(expected.completion, Completion::Returned(actual.clone()));
                assert!(expected.live.is_empty());
                assert!(!allowed.contains(&actual));
            }
            "record-spare-read" => {
                assert!(matches!(
                    error,
                    OwnedSequenceProofError::OutOfBounds {
                        index: 2,
                        initialized: 2,
                        ..
                    }
                ));
                let report = model::run(&p, &[R::Available, R::Available], 100_000).unwrap();
                assert_eq!(
                    report.completion,
                    Completion::Fault(model::Fault::IndexOutsidePrefix)
                );
            }
            "record-cap-beyond-profile" | "zero-width-cap-beyond-profile" => {
                let (requested, maximum) = if name.starts_with("record") {
                    (17, 16)
                } else {
                    (65, 64)
                };
                assert!(matches!(error, OwnedSequenceProofError::OutsideProfile {
                    requested:r, maximum:m, .. } if r == requested && m == maximum));
                let report = model::run(&p, &[], 100_000).unwrap();
                assert_eq!(
                    report.completion,
                    Completion::Incomplete(Incomplete::OutsideProfile)
                );
                assert_eq!(report.reserves_consumed, 0);
            }
            _ => panic!("unclassified teaching proof rejection {name}"),
        }
        dynamic_error += 1;
    }
    assert_eq!((typed_error, dynamic_error), (9, 5));
}

//! Private source-derived, register-only Fold corpus/report prerequisite.
//! Complete rows compare the original proof and independent machine gate.
//! Inconclusive controls are NOT typed machine histories or admission evidence.
//! Still test-only: no normal library endpoint, artifact, or publication.
use super::*;
use rable_logic::file_fold::{FileFoldReport, VerifiedFileFold};
use rable_semantics::{
    OpenFailure,
    bounded_file_fold_reference::Completion,
    file_validator_reference::{Fault, Incomplete},
};

const MAX_AGGREGATE: u64 = 96_000_000;
const MAX_CASES: usize = 80;

#[derive(Debug, Eq, PartialEq)]
enum Read {
    Data(Vec<u8>),
    Eof,
    Error,
}
#[derive(Debug, Eq, PartialEq)]
struct Case {
    name: String,
    reads: Vec<Read>,
    open: FileOpenPolicy,
    close: FileClosePolicy,
    cap: u64,
}
impl Case {
    fn new(name: String, reads: Vec<Read>) -> Self {
        Self {
            name,
            reads,
            open: FileOpenPolicy::Opened,
            close: FileClosePolicy::Closed,
            cap: 4096,
        }
    }
    fn observed_reads(&self) -> Vec<FileValidatorRead<'_>> {
        self.reads
            .iter()
            .map(|r| match r {
                Read::Data(bytes) => FileValidatorRead::Data(bytes),
                Read::Eof => FileValidatorRead::Eof,
                Read::Error => FileValidatorRead::Error,
            })
            .collect()
    }
    fn policy<'a>(&self, n: u64, reads: &'a [FileValidatorRead<'a>]) -> FileValidatorPolicy<'a> {
        FileValidatorPolicy {
            max_bytes: n,
            open: self.open,
            close: self.close,
            reads,
            allow_mmap_at_most: self.cap,
        }
    }
    fn interpret(&self, proof: &VerifiedFileFold, n: u64) -> R<FileFoldReport> {
        let reads: Vec<_> = self
            .reads
            .iter()
            .map(|r| match r {
                Read::Data(bytes) => ReadResponse::Data(bytes),
                Read::Eof => ReadResponse::Eof,
                Read::Error => ReadResponse::Error,
            })
            .collect();
        let reserve = |cap| {
            if cap <= self.cap {
                ReserveOutcome::Available
            } else {
                ReserveOutcome::Denied
            }
        };
        proof
            .interpret(Schedule {
                path_reserve: reserve(9),
                main_reserve: reserve(n),
                probe_reserve: reserve(1),
                open: match self.open {
                    FileOpenPolicy::Opened => OpenResponse::Opened,
                    FileOpenPolicy::Deny(_) => OpenResponse::Denied,
                },
                reads: &reads,
                close: match self.close {
                    FileClosePolicy::Closed => CloseResponse::Closed,
                    FileClosePolicy::Error => CloseResponse::Error,
                },
                release: ReleaseOutcome::Released,
            })
            .map_err(|why| err(&format!("{}: independent source: {why:?}", self.name)))
    }
}
fn fragmented(bytes: &[u8], partition: usize) -> Vec<Read> {
    let mut reads = bytes
        .chunks(partition)
        .map(|part| Read::Data(part.to_vec()))
        .collect::<Vec<_>>();
    reads.push(Read::Eof);
    reads
}
fn rows(n: u64) -> R<Vec<Case>> {
    if n > 4096 {
        return Err(err("generic Fold sample bound"));
    }
    let data = (0..n)
        .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
        .collect::<Vec<_>>();
    let mut rows = vec![];
    for len in BTreeSet::from([
        0,
        1.min(n),
        15.min(n),
        16.min(n),
        17.min(n),
        257.min(n),
        n.saturating_sub(1),
        n,
    ]) {
        for partition in [4096, 7] {
            let bytes = &data[..len as usize];
            rows.push(Case::new(
                format!("content {len} partition {partition}"),
                fragmented(bytes, partition),
            ));
            if len == n {
                let mut row = Case::new(
                    format!("content {len} partition {partition} close error"),
                    fragmented(bytes, partition),
                );
                row.close = FileClosePolicy::Error;
                rows.push(row);
            }
        }
    }
    if n > 0 {
        for octet in [0, b'A'] {
            rows.push(Case::new(
                format!("uniform {octet}"),
                fragmented(&vec![octet; n as usize], 4096),
            ));
        }
    }
    for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
        let mut reads = vec![];
        if n > 0 {
            reads.push(Read::Data(data.clone()));
        }
        reads.push(Read::Data(vec![255]));
        let mut row = Case::new(format!("overflow close {close:?}"), reads);
        row.close = close;
        rows.push(row);
    }
    for len in BTreeSet::from([0, n.saturating_sub(1), n]) {
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let mut reads = vec![];
            if len > 0 {
                reads.push(Read::Data(data[..len as usize].to_vec()));
            }
            reads.push(Read::Error);
            let mut row = Case::new(format!("read error at {len} close {close:?}"), reads);
            row.close = close;
            rows.push(row);
        }
    }
    for why in OpenFailure::ALL {
        let mut row = Case::new(format!("open denied {why:?}"), vec![]);
        row.open = FileOpenPolicy::Deny(why);
        rows.push(row);
    }
    for cap in [0, 9] {
        if cap == 9 && n <= 9 {
            continue;
        }
        let mut row = Case::new(format!("reserve denied cap {cap}"), vec![]);
        row.cap = cap;
        rows.push(row);
    }
    if rows.len() > MAX_CASES {
        return Err(err("generic Fold complete case count"));
    }
    Ok(rows)
}

/// The two controls have source classifications, but the current machine
/// observer returns only a diagnostic. Never promote this to a typed missing
/// machine history, complete result or native-ready certificate.
#[derive(Debug, Eq, PartialEq)]
enum UnsupportedControl {
    MissingReadWithoutMachineWitness,
    MalformedReadWithoutMachineWitness,
}
#[derive(Debug)]
struct CompleteRow {
    case: Case,
    source: FileFoldReport,
    // These are actual decoded counters after the original source/byte
    // comparator and source-bound Copy watcher. Not a complete machine trace.
    decoded: Observed,
    instruction_budget: u64,
}
#[derive(Debug)]
struct InconclusiveRow {
    case: Case,
    source: FileFoldReport,
    classification: UnsupportedControl,
    diagnostic: String,
}
#[derive(Debug)]
struct FiniteEvidence<'p> {
    proof: &'p VerifiedFileFold,
    limit: u64,
    complete: Vec<CompleteRow>,
    inconclusive: Vec<InconclusiveRow>,
    application: usize,
    transport: usize,
    exits: BTreeSet<u8>,
    roots: usize,
    ranked_backedges: usize,
    instructions: u64,
}
fn exact_diagnostic(error: &str, expected: &str) -> bool {
    error == expected
        || error
            .strip_prefix(expected)
            .and_then(|s| s.strip_prefix(" at 0x"))
            .and_then(|s| s.strip_suffix(" (Syscall)"))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
}
impl FiniteEvidence<'_> {
    /// Exact original proof identity only. This report has already been
    /// checked by the private retained-image model gate; it contains no
    /// machine witness for the two inconclusive controls.
    fn check_binding(&self, proof: &VerifiedFileFold) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.limit != proof.acquisition().plan().limit {
            return Err(err("generic Fold report original proof differs"));
        }
        let expected = rows(self.limit)?;
        if self.complete.len() != expected.len()
            || self
                .complete
                .iter()
                .zip(&expected)
                .any(|(actual, expected)| &actual.case != expected)
            || self.inconclusive.len() != 2
        {
            return Err(err("generic Fold report exact case inventory differs"));
        }
        let (mut applications, mut transports, mut roots, mut backedges, mut instructions) =
            (0, 0, 0, 0, 0u64);
        let mut exits = BTreeSet::new();
        for row in &self.complete {
            match row.source.completion {
                Completion::Application(value) if value == row.decoded.exit => applications += 1,
                Completion::Transport(why) if why.code() == row.decoded.exit => transports += 1,
                _ => return Err(err("generic Fold report completed classification differs")),
            }
            let expected_budget = MAX_AGGREGATE
                .checked_sub(2 * FUEL + instructions)
                .ok_or_else(|| err("generic Fold report aggregate fuel"))?
                .min(FUEL);
            if row.decoded.closure.roots != row.source.attempted.len()
                || row.decoded.closure.stack_ingress_words != 0
                || row.decoded.closure.stack_outgoing_words != 0
                || row.decoded.output.is_some()
                || !row.decoded.stdout.is_empty()
                || row.decoded.instructions == 0
                || row.decoded.instructions > row.instruction_budget
                || row.instruction_budget != expected_budget
            {
                return Err(err("generic Fold report retained complete row differs"));
            }
            roots += row.decoded.closure.roots;
            backedges += row.decoded.closure.backedges;
            instructions = instructions
                .checked_add(row.decoded.instructions)
                .ok_or_else(|| err("generic Fold report instruction count overflow"))?;
            exits.insert(row.decoded.exit);
        }
        if (applications, transports, roots, backedges, instructions)
            != (
                self.application,
                self.transport,
                self.roots,
                self.ranked_backedges,
                self.instructions,
            )
            || exits != self.exits
        {
            return Err(err("generic Fold report aggregate differs"));
        }
        let [missing, malformed] = self.inconclusive.as_slice() else {
            return Err(err("generic Fold report control inventory"));
        };
        for (row, expected_case, expected_classification) in [
            (
                missing,
                Case::new("missing read".into(), vec![]),
                UnsupportedControl::MissingReadWithoutMachineWitness,
            ),
            (
                malformed,
                Case::new("malformed read".into(), vec![Read::Data(vec![])]),
                UnsupportedControl::MalformedReadWithoutMachineWitness,
            ),
        ] {
            if row.case != expected_case
                || row.classification != expected_classification
                || !row.source.attempted.is_empty()
                || !exact_diagnostic(
                    &row.diagnostic,
                    control_diagnostic(&row.classification, &row.source, self.limit)?,
                )
            {
                return Err(err(
                    "generic Fold report inconclusive classification differs",
                ));
            }
        }
        Ok(())
    }
}
fn control_diagnostic(
    control: &UnsupportedControl,
    source: &FileFoldReport,
    n: u64,
) -> R<&'static str> {
    match (control, &source.completion) {
        (
            UnsupportedControl::MissingReadWithoutMachineWitness,
            Completion::AcquisitionIncomplete(Incomplete::MissingReadResponse),
        ) => Ok("file validator read schedule exhausted (inconclusive)"),
        (
            UnsupportedControl::MalformedReadWithoutMachineWitness,
            Completion::AcquisitionFault(Fault::MalformedData {
                requested,
                actual: 0,
            }),
        ) if *requested == n.max(1) => {
            Ok("file validator supplied data outside bounds (inconclusive)")
        }
        _ => Err(err(
            "generic Fold unsupported control source classification differs",
        )),
    }
}
fn finite_complete_rows(proof: &VerifiedFileFold) -> R<FiniteEvidence<'_>> {
    let n = proof.acquisition().plan().limit;
    let rows = rows(n)?;
    let candidate = Candidate::new(Source::Fold(proof))?;
    let mut evidence = FiniteEvidence {
        proof,
        limit: n,
        complete: vec![],
        inconclusive: vec![],
        application: 0,
        transport: 0,
        exits: BTreeSet::new(),
        roots: 0,
        ranked_backedges: 0,
        instructions: 0,
    };
    for row in rows {
        let source = row.interpret(proof, n)?;
        let (application, exit) = match source.completion {
            Completion::Application(value) => (true, value),
            Completion::Transport(why) => (false, why.code()),
            _ => return Err(err(&format!("{}: noncomplete source row", row.name))),
        };
        let fuel = MAX_AGGREGATE
            .checked_sub(2 * FUEL + evidence.instructions)
            .ok_or_else(|| err("generic Fold aggregate fuel"))?
            .min(FUEL);
        let reads = row.observed_reads();
        let actual = candidate.run(row.policy(n, &reads), &[], fuel)?;
        // The existing source-bound Copy watcher and acquisition comparator
        // check every callback argument/value/transition. This independent
        // root count comes from the source trace, never bytes.len() or a
        // hardcoded sample's rank formula.
        if actual.exit != exit
            || actual.closure.roots != source.attempted.len()
            || actual.closure.stack_ingress_words != 0
            || actual.closure.stack_outgoing_words != 0
            || actual.output.is_some()
            || !actual.stdout.is_empty()
        {
            return Err(err(&format!(
                "{}: decoded/source complete row differs",
                row.name
            )));
        }
        evidence.application += usize::from(application);
        evidence.transport += usize::from(!application);
        evidence.exits.insert(exit);
        evidence.roots += actual.closure.roots;
        evidence.ranked_backedges += actual.closure.backedges;
        evidence.instructions = evidence
            .instructions
            .checked_add(actual.instructions)
            .ok_or_else(|| err("generic Fold instruction count overflow"))?;
        evidence.complete.push(CompleteRow {
            case: row,
            source,
            decoded: actual,
            instruction_budget: fuel,
        });
    }
    for (row, control) in [
        (
            Case::new("missing read".into(), vec![]),
            UnsupportedControl::MissingReadWithoutMachineWitness,
        ),
        (
            Case::new("malformed read".into(), vec![Read::Data(vec![])]),
            UnsupportedControl::MalformedReadWithoutMachineWitness,
        ),
    ] {
        let source = row.interpret(proof, n)?;
        let expected = control_diagnostic(&control, &source, n)?;
        if !source.attempted.is_empty() {
            return Err(err("generic Fold unsupported control attempted callback"));
        }
        let reads = row.observed_reads();
        let failure = candidate
            .run(row.policy(n, &reads), &[], FUEL)
            .err()
            .ok_or_else(|| err("generic Fold unsupported control yielded completed output"))?;
        if !exact_diagnostic(&failure, expected) {
            return Err(err(&format!(
                "generic Fold unsupported control rejected for unrelated reason: {failure}"
            )));
        }
        evidence.inconclusive.push(InconclusiveRow {
            case: row,
            source,
            classification: control,
            diagnostic: failure,
        });
    }
    if evidence.application == 0
        || evidence.transport == 0
        || evidence.roots == 0
        || evidence.instructions == 0
        || evidence.instructions > MAX_AGGREGATE - 2 * FUEL
        || evidence.inconclusive.len() != 2
    {
        return Err(err("generic Fold finite coverage incomplete"));
    }
    candidate.check()?;
    evidence.check_binding(proof)?;
    Ok(evidence)
}

#[test]
fn exact_register_fold_generic_nonfixture_sources_keep_inconclusive_separate() {
    use rable_logic::file_fold::verify_fixed_file_fold;
    use rable_mir::pure_file_fold::lower_standalone;
    const SOURCE: &str = r#"
struct State{count:u64}
#[verified] #[total] fn fold_init()->State{return new State{count:0};}
#[verified] #[total] fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096} requires{used>=1 && used<=16}
{let mut count:u64=s.count+used;if count>4096{count=4096;}return new State{count:count};}
#[verified] #[total] fn fold_finish(s:State)->u8 ensures{result<=127}{return 23;}
"#;
    for (n, value) in [(0, 23), (17, 71)] {
        let source = SOURCE.replace("return 23;", &format!("return {value};"));
        let pure = lower_standalone(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&pure, n).unwrap();
        let mut evidence = finite_complete_rows(&proof).unwrap();
        evidence.check_binding(&proof).unwrap();
        let detached = verify_fixed_file_fold(&pure, n).unwrap();
        assert!(evidence.check_binding(&detached).is_err());
        assert_eq!(
            evidence.application + evidence.transport,
            rows(n).unwrap().len()
        );
        assert!(evidence.exits.contains(&value));
        assert_eq!(evidence.ranked_backedges, 0); // these sources have no loop
        assert_eq!(
            evidence
                .inconclusive
                .iter()
                .map(|row| &row.classification)
                .collect::<Vec<_>>(),
            [
                &UnsupportedControl::MissingReadWithoutMachineWitness,
                &UnsupportedControl::MalformedReadWithoutMachineWitness
            ]
        );
        let prior = evidence.complete[0].decoded.instructions;
        evidence.complete[0].decoded.instructions = 0;
        assert!(evidence.check_binding(&proof).is_err());
        evidence.complete[0].decoded.instructions = prior;
        evidence.inconclusive.swap(0, 1);
        assert!(evidence.check_binding(&proof).is_err());
        evidence.inconclusive.swap(0, 1);
        evidence.check_binding(&proof).unwrap();
    }
    assert!(rows(4097).is_err());
}

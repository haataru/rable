//! Bounded single-line report profile. Build only compiler-owned objects,
//! validate exact bytes against source reference and decoder before controlled
//! native validation, then publish atomically without overwriting.
use super::*;
use rable_logic::{LineReportStatusProof, REPORT_WRITE_FAILED};
use rable_semantics::{
    ElfPureLineReportObservation, ReportWriteCompletion, ReportWriteReply,
    bounded_report_write::{self as abstract_write, Completion, WriteReply},
    model_linux_pure_line_report_elf,
};

const WRITE: &str = "rable_io_write_byte";

fn caller_object() -> Result<Vec<u8>, String> {
    if profile::CAPACITY != 16 || profile::MAX_READS != 17 || abstract_write::CAPACITY != 16 {
        return Err("unsupported fixed report capacity".into());
    }
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-line-report", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let read = import(&mut module, READ, 0, 1)?;
    let helper = import(&mut module, HELPER, 6, 2)?;
    let write = import(&mut module, WRITE, 1, 1)?;
    let mut ctx = module.make_context();
    ctx.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    ctx.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &ctx.func.signature)
        .map_err(|e| e.to_string())?;
    let read = module.declare_func_in_func(read, &mut ctx.func);
    let helper = module.declare_func_in_func(helper, &mut ctx.func);
    let write = module.declare_func_in_func(write, &mut ctx.func);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);

    // Reuse the exact existing bounded line read framing. At its join
    // all four immutable words denote one completed read observation.
    let tuple = framed_line(&mut b, read)?;
    let [lo, hi, used, kind] = tuple.as_slice() else {
        return Err("invalid terminal report tuple".into());
    };
    let mut fields = Vec::new();
    for field in 0..4 {
        let selector = b.ins().iconst(I64, field);
        let inspect = b.ins().iconst(I64, 1);
        let q = b
            .ins()
            .call(helper, &[*lo, *hi, *used, *kind, selector, inspect]);
        let [status, value] = b
            .inst_results(q)
            .to_vec()
            .try_into()
            .map_err(|_| "invalid report query ABI")?;
        check_equal(&mut b, status, 0);
        check_equal(&mut b, value, 1);
        let inspect = b.ins().iconst(I64, 0);
        let call = b
            .ins()
            .call(helper, &[*lo, *hi, *used, *kind, selector, inspect]);
        let [status, value] = b
            .inst_results(call)
            .to_vec()
            .try_into()
            .map_err(|_| "invalid report value ABI")?;
        check_equal(&mut b, status, 0);
        fields.push(value);
    }
    let [out_lo, out_hi, extent, status] = fields.as_slice() else {
        return Err("missing report fields".into());
    };
    // These are independently established by the bound pure proof. Check
    // full words before the output operation, never silently truncate.
    let extent_ok = b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, *extent, 16);
    b.ins().trapz(extent_ok, TRAP);
    let status_ok = b.ins().icmp_imm(
        IntCC::UnsignedLessThan,
        *status,
        i64::from(REPORT_WRITE_FAILED),
    );
    b.ins().trapz(status_ok, TRAP);

    let complete = b.create_block();
    let failure = b.create_block();
    b.append_block_param(failure, I64);
    // Exactly sixteen acyclic write stages. Each stage is reached only
    // after prior success; if offset == extent, complete without writing.
    // The full output words are extracted with fixed shifts and a byte mask;
    // no variable memory index, caller address, or descriptor can occur.
    for i in 0..16 {
        let write_byte = b.create_block();
        let active = b.ins().icmp_imm(IntCC::UnsignedGreaterThan, *extent, i);
        b.ins().brif(active, write_byte, &[], complete, &[]);
        b.switch_to_block(write_byte);
        let word = if i < 8 { *out_lo } else { *out_hi };
        let shift = (i % 8) * 8;
        let shifted = if shift == 0 {
            word
        } else {
            b.ins().ushr_imm(word, shift)
        };
        let byte = b.ins().band_imm(shifted, 255);
        let call = b.ins().call(write, &[byte]);
        let result = b.inst_results(call)[0];
        let ok = b.ins().icmp_imm(IntCC::Equal, result, 0);
        let next = if i == 15 { complete } else { b.create_block() };
        b.ins().brif(ok, next, &[], failure, &[result]);
        if i != 15 {
            b.switch_to_block(next);
        }
    }
    b.switch_to_block(complete);
    b.ins().return_(&[*status]);
    b.switch_to_block(failure);
    let result = b.block_params(failure)[0];
    check_equal(&mut b, result, -1);
    let code = b.ins().iconst(I64, i64::from(REPORT_WRITE_FAILED));
    b.ins().return_(&[code]);
    b.seal_all_blocks();
    b.finalize();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut ctx)
        .map_err(|e| e.to_string())?;
    if ctx
        .compiled_code()
        .ok_or("missing report caller code")?
        .frame_size
        > CALLER_FRAME_LIMIT
    {
        return Err("report caller frame exceeds budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &bytes,
        &[READ, WRITE, HELPER].into(),
        &["rable_main"].into(),
    )?;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes)
        .map_err(|e| e.to_string())?;
    let relocations = |name| {
        file.sections()
            .flat_map(|section| section.relocations())
            .filter(|(_, r)| {
                if let RelocationTarget::Symbol(id) = r.target() {
                    file.symbol_by_index(id)
                        .is_ok_and(|symbol| symbol.name() == Ok(name))
                } else {
                    false
                }
            })
            .count()
    };
    if relocations(READ) != 17 || relocations(HELPER) != 8 || relocations(WRITE) != 16 {
        return Err("report relocation counts differ from fixed stages".into());
    }
    Ok(bytes)
}

fn build_private(
    proof: &LineReportStatusProof,
    directory: &Path,
) -> Result<(PathBuf, Vec<u8>), String> {
    let output = directory.join("report-candidate");
    let caller = caller_object()?;
    let ordinary = proof.checked_ordinary()?;
    let graph = ordinary.program();
    // Existing ordinary scalar emitter, fixed entry and internal proof token.
    let selected = rable_mir::freestanding_scalar_entry(graph, "main")?;
    let helper = object_for_graph(
        graph,
        graph_for_entry(graph, selected, true)?,
        NativeTarget::ScalarFreestanding,
        |name, id| ordinary.check_proved(name, id),
        |name, block| ordinary.block_unreachable(name, block),
    )?;
    freestanding::validate_scalar(&helper)?;
    let runtime = io_link::compile_runtime()?;
    link_parts_with_helper(&caller, None, Some(&runtime), Some(&helper), &output)?;
    let bytes = read_candidate(&output)?;
    Ok((output, bytes))
}

#[cfg(test)]
fn source() -> LineReportStatusProof {
    use rable_mir::RawModuleUnit;
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let mut units = Vec::new();
    let mut offset = 0;
    for (name, root) in [
        ("temperature_line_output_example", true),
        ("outcome", false),
        ("temperature_token", false),
        ("temperature_line", false),
        ("temperature_line_transport", false),
        ("temperature_excursions", false),
        ("temperature_line_compact", false),
        ("temperature_line_classification", false),
        ("temperature_report", false),
        ("temperature_line_report", false),
        ("temperature_line_presentation", false),
    ] {
        let text = fs::read_to_string(library.join(format!("{name}.rb"))).unwrap();
        units.push(RawModuleUnit {
            path: if root { vec![] } else { vec![name.into()] },
            offset,
            file: rable_syntax::parse_project_module(&text).unwrap(),
        });
        offset += text.len() + 1;
    }
    let plan = rable_mir::pure_line_output::lower_project(units).unwrap();
    let proof = rable_logic::verify_pure_line_output(&plan).unwrap();
    rable_logic::prove_line_report_status(proof).unwrap()
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Expected {
    kind: u8,
    lo: u64,
    hi: u64,
    used: u8,
    attempts: u8,
    consumed: u8,
    out_lo: u64,
    out_hi: u64,
    out_used: u8,
    status: u8,
}

impl Expected {
    fn fields(&self) -> [u64; 4] {
        [
            self.out_lo,
            self.out_hi,
            u64::from(self.out_used),
            u64::from(self.status),
        ]
    }
    fn target(&self) -> Result<Vec<u8>, String> {
        let mut bytes = self.out_lo.to_le_bytes().to_vec();
        bytes.extend(self.out_hi.to_le_bytes());
        Ok(bytes
            .get(..usize::from(self.out_used))
            .ok_or("report extent outside capacity")?
            .to_vec())
    }
    fn model_only(&self) -> bool {
        self.kind == profile::READ_ERROR && self.used != 0
    }
}

fn replies(case: &Schedule) -> Vec<ReadOutcome> {
    case.data
        .iter()
        .copied()
        .map(ReadOutcome::Byte)
        .chain([case.end])
        .collect()
}
fn modeled_reads(case: &Schedule) -> Vec<Stdin> {
    replies(case)
        .into_iter()
        .map(|r| match r {
            ReadOutcome::Byte(n) => Stdin::Byte(n),
            ReadOutcome::Eof => Stdin::Eof,
            ReadOutcome::Error => Stdin::Error,
        })
        .collect()
}

fn expected(proof: &LineReportStatusProof, case: &Schedule) -> Result<Expected, String> {
    let replies = replies(case);
    let observation = proof
        .source()
        .interpret(&replies)
        .map_err(|why| format!("source report reference: {why:?}"))?;
    let read = observation.input();
    let out = observation.output();
    if replies.get(usize::from(read.attempts)..) != Some(read.unused)
        || out.used() > 16
        || out.status() == REPORT_WRITE_FAILED
    {
        return Err("invalid source reference report".into());
    }
    Ok(Expected {
        kind: read.kind.code(),
        lo: read.lo,
        hi: read.hi,
        used: read.used,
        attempts: read.attempts,
        consumed: read.consumed,
        out_lo: out.lo(),
        out_hi: out.hi(),
        out_used: out.used(),
        status: out.status(),
    })
}

fn check_model(
    bytes: &[u8],
    helper_entry: u64,
    case: &Schedule,
    expected: &Expected,
    writes: &[ReportWriteReply],
) -> Result<ElfPureLineReportObservation, String> {
    let reads = modeled_reads(case);
    let target = expected.target()?;
    let abstract_replies: Vec<_> = writes
        .iter()
        .map(|r| match r {
            ReportWriteReply::Success => WriteReply::Progress(1),
            ReportWriteReply::ZeroProgress => WriteReply::ZeroProgress,
            ReportWriteReply::Error => WriteReply::Error,
        })
        .collect();
    let abstract_observation = abstract_write::observe(&target, &abstract_replies)
        .map_err(|_| "source report exceeds abstract capacity")?;
    let completion = match abstract_observation.completion {
        Completion::Complete => ReportWriteCompletion::Complete,
        Completion::ZeroProgress => ReportWriteCompletion::ZeroProgress,
        Completion::WriteError => ReportWriteCompletion::WriteError,
        _ => return Err("incomplete or malformed abstract report".into()),
    };
    let status = if completion == ReportWriteCompletion::Complete {
        expected.status
    } else {
        REPORT_WRITE_FAILED
    };
    let model = model_linux_pure_line_report_elf(bytes, MODEL_FUEL, &reads, writes)
        .map_err(|why| format!("decoded report {case:?}: {why}"))?;
    if reads.get(..usize::from(expected.attempts)) != Some(model.stream.reads.as_slice())
        || reads.len().checked_sub(usize::from(expected.attempts)) != Some(model.unused_reads)
        || model.helper_entry != helper_entry
        || model.completion != completion
        || model.source_status != expected.status
        || model.stream.elf.exit_arg != u64::from(status)
        || model.stream.elf.exit != status
        || model.accepted_bytes() != abstract_observation.delivered
        || model.unused_writes != abstract_observation.unused.len()
        || model.writes.len() != abstract_observation.events.len()
    {
        return Err(format!(
            "decoded report observation mismatch: {case:?}: {model:?}"
        ));
    }
    for (i, call) in model.calls.iter().enumerate() {
        let selector = i / 2;
        let inspect = i % 2 == 0;
        if [call.lo, call.hi, call.used, call.kind]
            != [
                expected.lo,
                expected.hi,
                u64::from(expected.used),
                u64::from(expected.kind),
            ]
            || call.selector != selector as u64
            || call.inspect != u64::from(inspect)
            || call.status != 0
            || call.value
                != if inspect {
                    1
                } else {
                    expected.fields()[selector]
                }
        {
            return Err(format!(
                "decoded report field call mismatch: {case:?}: {call:?}"
            ));
        }
    }
    // Logical abstract requests are remaining suffixes; the machine
    // performs only single-byte requests. Each machine attempt refines the
    // corresponding abstract offset, first byte and accepted prefix.
    for (i, (actual, abstract_event)) in model
        .writes
        .iter()
        .zip(&abstract_observation.events)
        .enumerate()
    {
        let accepted = target
            .get(i..i + usize::from(actual.reply == ReportWriteReply::Success))
            .ok_or("decoded report wrote outside active extent")?;
        if abstract_event.offset != i
            || abstract_event.requested.first() != Some(&actual.byte)
            || Some(&actual.reply) != writes.get(i)
            || abstract_event.accepted != accepted
        {
            return Err(format!(
                "decoded report attempted byte mismatch: {case:?}: {actual:?}"
            ));
        }
    }
    Ok(model)
}

// The independent Python oracle supplies literal numeric/framing values
// and write observations, never a graph, object path or native target.
#[cfg(test)]
struct OracleCase {
    case: Schedule,
    expected: Expected,
    unused_reads: usize,
    writes: Vec<ReportWriteReply>,
    completion: Completion,
    attempted: Vec<u8>,
    accepted: Vec<u8>,
    attempted_replies: Vec<ReportWriteReply>,
    unused_writes: Vec<ReportWriteReply>,
    exit: Option<u8>,
}

#[cfg(test)]
fn oracle_rows() -> Vec<OracleCase> {
    let integration = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/integration");
    let script = r#"
from bounded_line_report_cases import corpus, rows, self_test
cases=corpus()
assert self_test(cases)==(2241,252,126,54)
for r in rows(cases):
    if r['fixture'] != 'measurement':
        continue
    print(r['input_hex'],r['terminal'],r['kind'],r['lo'],r['hi'],r['used'],
          r['read_attempts'],r['read_consumed'],r['unused_read_replies'],
          r['report_lo'],r['report_hi'],r['report_used'],r['source_status'],r['report_hex'],
          ','.join(r['write_replies']),r['write_completion'],r['attempted_hex'],r['accepted_hex'],
          ','.join(r['attempted_replies']),','.join(r['unused_write_replies']),r['expected_exit'],sep='\t')
"#;
    let result = Command::new("python3")
        .current_dir(integration)
        .args(["-B", "-c", script])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let decode_hex = |hex: &str| {
        assert!(hex.len().is_multiple_of(2) && hex.len() <= 32);
        (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect::<Vec<_>>()
    };
    let decode_writes = |text: &str| {
        if text.is_empty() {
            return vec![];
        }
        text.split(',')
            .map(|r| match r {
                "success" => ReportWriteReply::Success,
                "zero" => ReportWriteReply::ZeroProgress,
                "error" => ReportWriteReply::Error,
                _ => panic!("invalid independent write response {r}"),
            })
            .collect()
    };
    let out = String::from_utf8(result.stdout).unwrap();
    let rows: Vec<_> = out
        .lines()
        .map(|row| {
            let [
                hex,
                end,
                kind,
                lo,
                hi,
                used,
                attempts,
                consumed,
                unused_reads,
                out_lo,
                out_hi,
                out_used,
                status,
                target,
                replies,
                completion,
                attempted,
                accepted,
                attempted_replies,
                unused_writes,
                exit,
            ]: [&str; 21] = row.split('\t').collect::<Vec<_>>().try_into().unwrap();
            let expected = Expected {
                kind: kind.parse().unwrap(),
                lo: lo.parse().unwrap(),
                hi: hi.parse().unwrap(),
                used: used.parse().unwrap(),
                attempts: attempts.parse().unwrap(),
                consumed: consumed.parse().unwrap(),
                out_lo: out_lo.parse().unwrap(),
                out_hi: out_hi.parse().unwrap(),
                out_used: out_used.parse().unwrap(),
                status: status.parse().unwrap(),
            };
            assert_eq!(expected.target().unwrap(), decode_hex(target));
            OracleCase {
                case: schedule(hex, end).unwrap(),
                expected,
                unused_reads: unused_reads.parse().unwrap(),
                writes: decode_writes(replies),
                completion: match completion {
                    "complete" => Completion::Complete,
                    "zero_progress" => Completion::ZeroProgress,
                    "write_error" => Completion::WriteError,
                    "incomplete" => Completion::Incomplete,
                    _ => panic!("invalid independent completion"),
                },
                attempted: decode_hex(attempted),
                accepted: decode_hex(accepted),
                attempted_replies: decode_writes(attempted_replies),
                unused_writes: decode_writes(unused_writes),
                exit: if exit == "None" {
                    None
                } else {
                    Some(exit.parse().unwrap())
                },
            }
        })
        .collect();
    assert_eq!(rows.len(), 2241);
    rows
}

#[cfg(test)]
fn abstract_matches_oracle(row: &OracleCase) {
    let target = row.expected.target().unwrap();
    let responses: Vec<_> = row
        .writes
        .iter()
        .map(|r| match r {
            ReportWriteReply::Success => WriteReply::Progress(1),
            ReportWriteReply::ZeroProgress => WriteReply::ZeroProgress,
            ReportWriteReply::Error => WriteReply::Error,
        })
        .collect();
    let observed = abstract_write::observe(&target, &responses).unwrap();
    assert_eq!(observed.completion, row.completion);
    assert_eq!(observed.delivered, row.accepted);
    assert_eq!(observed.events.len(), row.attempted.len());
    assert_eq!(observed.unused.len(), row.unused_writes.len());
    for (i, event) in observed.events.iter().enumerate() {
        assert_eq!(event.offset, i);
        assert_eq!(event.requested.first(), Some(&row.attempted[i]));
        assert_eq!(event.reply, responses[i]);
        assert_eq!(row.attempted_replies[i], row.writes[i]);
    }
    assert_eq!(&row.writes[observed.events.len()..], row.unused_writes);
}

/// Counts of actual finite checks, not a universal machine-code theorem.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LineReportArtifactReport {
    pub modeled_complete_cases: usize,
    pub modeled_write_failures: usize,
    pub modeled_incomplete_writes: usize,
    pub native_complete_cases: usize,
    pub native_initial_write_errors: usize,
    pub model_only_prefix_errors: usize,
    pub modeled_helper_calls: usize,
}

#[derive(Clone)]
struct ControlledCase {
    case: Schedule,
    expected: Expected,
    accepted: Vec<u8>,
    exit: u8,
    first_error: bool,
}

impl ControlledCase {
    /// Select only physically controllable observations from an already
    /// compared actual decoded trace. There is no externally supplied result.
    fn from_decoded(
        case: &Schedule,
        expected: &Expected,
        decoded: &ElfPureLineReportObservation,
    ) -> Result<Option<Self>, String> {
        if expected.model_only() {
            return Ok(None);
        }
        let accepted = decoded.accepted_bytes();
        let first_error = match decoded.completion {
            ReportWriteCompletion::Complete => {
                if accepted != expected.target()? || decoded.stream.elf.exit != expected.status {
                    return Err("unmatched decoded success cannot be controlled".into());
                }
                false
            }
            ReportWriteCompletion::WriteError
                if decoded.writes.len() == 1
                    && decoded.writes[0].reply == ReportWriteReply::Error
                    && accepted.is_empty()
                    && decoded.stream.elf.exit == REPORT_WRITE_FAILED =>
            {
                true
            }
            _ => return Ok(None),
        };
        Ok(Some(Self {
            case: case.clone(),
            expected: expected.clone(),
            accepted,
            exit: decoded.stream.elf.exit,
            first_error,
        }))
    }
}

/// Private marker for the exact generated bytes after every scheduled
/// pure source/reference/decoder gate has passed. Only its selected
/// physically controllable observations may reach the local test runner.
struct ModeledFixture<'a> {
    bytes: &'a [u8],
    cases: Vec<ControlledCase>,
    report: LineReportArtifactReport,
}

fn check_incomplete_write(
    bytes: &[u8],
    case: &Schedule,
    expected: &Expected,
    offset: usize,
) -> Result<(), String> {
    let target = expected.target()?;
    if offset >= target.len() {
        return Err("invalid incomplete report schedule".into());
    }
    let abstract_replies = vec![WriteReply::Progress(1); offset];
    let observation = abstract_write::observe(&target, &abstract_replies)
        .map_err(|_| "source report exceeds abstract capacity")?;
    if observation.completion != Completion::Incomplete
        || observation.delivered != target[..offset]
        || !observation.unused.is_empty()
    {
        return Err("abstract reference did not observe incomplete report".into());
    }
    let writes = vec![ReportWriteReply::Success; offset];
    match model_linux_pure_line_report_elf(bytes, MODEL_FUEL, &modeled_reads(case), &writes) {
        Err(why) if why.contains("report write schedule exhausted") => Ok(()),
        Err(why) => Err(format!(
            "unexpected incomplete report decoder result: {why}"
        )),
        Ok(_) => Err("incomplete write schedule produced a decoded exit".into()),
    }
}

/// Build expectations only from the actual checked source on the fixed
/// input corpus, then compare the independently decoded artifact. No
/// Python, external fixture results, or particular status/text mapping
/// participates in this production gate.
fn validate_source_model<'a>(
    proof: &LineReportStatusProof,
    bytes: &'a [u8],
) -> Result<ModeledFixture<'a>, String> {
    let helper_entry = crate::pure_byte_io::helper_entry(bytes)?;
    let fixed = schedules()?;
    let mut report = LineReportArtifactReport::default();
    let mut cases = Vec::new();
    let mut representative = BTreeMap::<u8, (Schedule, Expected)>::new();
    for (index, case) in fixed.iter().enumerate() {
        let expected = expected(proof, case)?;
        let mut writes = vec![ReportWriteReply::Success; usize::from(expected.out_used)];
        // Extra completed responses must stay unused after the active
        // report is complete, including extent zero.
        writes.extend([ReportWriteReply::ZeroProgress, ReportWriteReply::Error]);
        let decoded = check_model(bytes, helper_entry, case, &expected, &writes)
            .map_err(|why| format!("source report case {}: {why}", index + 1))?;
        if decoded.completion != ReportWriteCompletion::Complete {
            return Err("source report success schedule did not complete".into());
        }
        report.modeled_complete_cases += 1;
        report.modeled_helper_calls += decoded.calls.len();
        report.model_only_prefix_errors += usize::from(expected.model_only());
        if let Some(native) = ControlledCase::from_decoded(case, &expected, &decoded)? {
            cases.push(native);
        }
        // Cover every observed extent, not application-specific statuses.
        // Prefer a physically controllable representative when possible.
        // This keeps extra models bounded by 3*(1+...+16)=408.
        if representative
            .get(&expected.out_used)
            .is_none_or(|(_, old)| old.model_only() && !expected.model_only())
        {
            representative.insert(expected.out_used, (case.clone(), expected));
        }
    }
    if report.modeled_complete_cases != MODEL_CASES
        || report.model_only_prefix_errors != MODEL_ONLY_CASES
        || cases.len() != NATIVE_CASES
        || representative.is_empty()
        || representative.len() > 17
    {
        return Err("bounded report corpus coverage incomplete".into());
    }
    for (extent, (case, expected)) in &representative {
        for offset in 0..usize::from(*extent) {
            for reply in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
                let mut writes = vec![ReportWriteReply::Success; offset];
                // No retry after unsuccessful completed write.
                writes.extend([reply, ReportWriteReply::Success, ReportWriteReply::Error]);
                let decoded = check_model(bytes, helper_entry, case, expected, &writes)?;
                let want = if reply == ReportWriteReply::Error {
                    ReportWriteCompletion::WriteError
                } else {
                    ReportWriteCompletion::ZeroProgress
                };
                if decoded.completion != want {
                    return Err("source report failed-write schedule did not match".into());
                }
                report.modeled_write_failures += 1;
                report.modeled_helper_calls += decoded.calls.len();
                if let Some(native) = ControlledCase::from_decoded(case, expected, &decoded)? {
                    cases.push(native);
                }
            }
            check_incomplete_write(bytes, case, expected, offset)?;
            report.modeled_incomplete_writes += 1;
        }
    }
    let sum: usize = representative.keys().map(|n| usize::from(*n)).sum();
    let want_initial = representative
        .iter()
        .filter(|(extent, (_, expected))| **extent != 0 && !expected.model_only())
        .count();
    if sum > 136
        || report.modeled_incomplete_writes != sum
        || report.modeled_write_failures != 2 * sum
        || report.modeled_helper_calls != 8 * (MODEL_CASES + 2 * sum)
        || cases.len() != NATIVE_CASES + want_initial
        || cases.iter().filter(|c| c.first_error).count() != want_initial
    {
        return Err("bounded report write corpus coverage incomplete".into());
    }
    for read in [&[][..], &[Stdin::Byte(b'X')][..]] {
        match model_linux_pure_line_report_elf(
            bytes,
            MODEL_FUEL,
            read,
            &[ReportWriteReply::Success; 16],
        ) {
            Err(why) if why.contains("stream read schedule exhausted") => (),
            Err(why) => return Err(format!("unexpected incomplete read decoder result: {why}")),
            Ok(_) => return Err("incomplete read schedule produced a decoded report".into()),
        }
    }
    Ok(ModeledFixture {
        bytes,
        cases,
        report,
    })
}
/// This entire gate uses only the independent decoder and actual pure MIR
/// reference. The candidate must not be executed on the host here.
#[cfg(test)]
fn validate_oracle_model<'a>(
    proof: &LineReportStatusProof,
    bytes: &'a [u8],
    rows: &[OracleCase],
) -> Result<ModeledFixture<'a>, String> {
    let helper_entry = crate::pure_byte_io::helper_entry(bytes)?;
    let fixed = schedules()?;
    assert_eq!(fixed.len(), MODEL_CASES);
    assert!(fixed.iter().zip(rows).all(|(a, b)| a == &b.case));
    let mut verified: Vec<(&Schedule, Expected)> = Vec::new();
    let mut cases = Vec::new();
    let mut count_complete = 0;
    let mut count_failed = 0;
    let mut count_incomplete = 0;
    let mut model_only = 0;
    let mut statuses = BTreeSet::new();
    for (index, row) in rows.iter().enumerate() {
        let expected = if index < MODEL_CASES {
            let value = expected(proof, &row.case)?;
            verified.push((&row.case, value.clone()));
            model_only += usize::from(value.model_only());
            statuses.insert(value.status);
            value
        } else {
            verified
                .iter()
                .find(|(case, _)| *case == &row.case)
                .ok_or("interruption not grounded in complete read corpus")?
                .1
                .clone()
        };
        assert_eq!(
            expected, row.expected,
            "independent source report mismatch at {index}"
        );
        assert_eq!(
            modeled_reads(&row.case).len() - usize::from(expected.attempts),
            row.unused_reads
        );
        abstract_matches_oracle(row);
        if row.completion == Completion::Incomplete {
            assert_eq!(row.exit, None);
            let error = model_linux_pure_line_report_elf(
                bytes,
                MODEL_FUEL,
                &modeled_reads(&row.case),
                &row.writes,
            )
            .unwrap_err();
            assert!(error.contains("report write schedule exhausted"), "{error}");
            count_incomplete += 1;
            continue;
        }
        let decoded = check_model(bytes, helper_entry, &row.case, &expected, &row.writes)
            .map_err(|why| format!("report case {}: {why}", index + 1))?;
        assert_eq!(decoded.stream.elf.exit_arg, u64::from(row.exit.unwrap()));
        assert_eq!(decoded.stream.elf.exit, row.exit.unwrap());
        assert_eq!(decoded.accepted_bytes(), row.accepted);
        assert_eq!(
            decoded.writes.iter().map(|w| w.byte).collect::<Vec<_>>(),
            row.attempted
        );
        assert_eq!(
            decoded.writes.iter().map(|w| w.reply).collect::<Vec<_>>(),
            row.attempted_replies
        );
        assert_eq!(decoded.unused_writes, row.unused_writes.len());
        assert_eq!(decoded.unused_reads, row.unused_reads);
        if let Some(native) = ControlledCase::from_decoded(&row.case, &expected, &decoded)? {
            cases.push(native);
        }
        if row.completion == Completion::Complete {
            count_complete += 1;
        } else {
            count_failed += 1;
        }
    }
    assert_eq!(
        (count_complete, count_failed, count_incomplete, model_only),
        (1863, 252, 126, 25)
    );
    assert_eq!(
        statuses,
        BTreeSet::from([0, 1, 2, 3, 4, 5, 6, 64, 65, 66, 67, 80, 81])
    );
    for read in [&[][..], &[Stdin::Byte(b'X')][..]] {
        assert!(
            model_linux_pure_line_report_elf(
                bytes,
                MODEL_FUEL,
                read,
                &[ReportWriteReply::Success; 16]
            )
            .is_err()
        );
    }
    eprintln!(
        "PASS {count_complete} report source/decoded success cases, {count_failed} completed write failures, {count_incomplete} incomplete write schedules, {model_only} model-only read errors; no host execution"
    );
    assert_eq!(cases.len(), NATIVE_CASES + 13);
    assert_eq!(cases.iter().filter(|c| c.first_error).count(), 13);
    Ok(ModeledFixture {
        bytes,
        cases,
        report: LineReportArtifactReport {
            modeled_complete_cases: count_complete,
            modeled_write_failures: count_failed,
            modeled_incomplete_writes: count_incomplete,
            modeled_helper_calls: 8 * (count_complete + count_failed),
            model_only_prefix_errors: model_only,
            ..Default::default()
        },
    })
}

// Only physically controllable complete reads/writes and a first failed
// write on a read-only private stdout fixture are executable regressions.
// A closed/read-error input after a prefix, a partial output failure, and a
// zero-progress response remain exclusively abstract/model observations.
fn controlled_case(candidate: &Path, directory: &Path, row: &ControlledCase) -> Result<(), String> {
    if row.expected.model_only() {
        return Err("uncontrollable partial read error is model-only".into());
    }
    let fail = row.first_error;
    let exit = row.exit;
    if fail {
        if !row.accepted.is_empty() || exit != REPORT_WRITE_FAILED || row.expected.out_used == 0 {
            return Err("invalid controlled first write error".into());
        }
    } else if row.accepted != row.expected.target()? || exit != row.expected.status {
        return Err("invalid controlled completed report".into());
    }
    let path = directory.join("stdin");
    let out = directory.join("stdout");
    let err = directory.join("stderr");
    fs::write(&path, &row.case.data).map_err(|e| e.to_string())?;
    fs::write(&out, []).map_err(|e| e.to_string())?;
    fs::write(&err, []).map_err(|e| e.to_string())?;
    let mut input = if row.expected.kind == profile::READ_ERROR {
        fs::OpenOptions::new().write(true).open(&path)
    } else {
        fs::File::open(&path)
    }
    .map_err(|e| e.to_string())?;
    let output = if fail {
        // Ordinary read-only descriptor, same safe fixture convention as
        // existing byte stdio validation. No real external output target.
        fs::File::open(&out)
    } else {
        fs::OpenOptions::new().write(true).open(&out)
    }
    .map_err(|e| e.to_string())?;
    let mut child = Command::new(candidate)
        .env_clear()
        .current_dir(directory)
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(
            fs::OpenOptions::new()
                .write(true)
                .open(&err)
                .map_err(|e| e.to_string())?,
        )
        .spawn()
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    loop {
        // Watchdog for the exact compiler-produced candidate. This is
        // observable size polling, not an OS quota or an adversarial sandbox.
        let bounded = fs::metadata(&out).is_ok_and(|m| m.len() <= row.accepted.len() as u64)
            && fs::metadata(&err).is_ok_and(|m| m.len() == 0);
        match child.try_wait() {
            Ok(Some(status)) if bounded => {
                let consumed = input.stream_position().map_err(|e| e.to_string())?;
                // Recheck lengths after exit before reading the bounded file.
                if !fs::metadata(&out).is_ok_and(|m| m.len() == row.accepted.len() as u64)
                    || !fs::metadata(&err).is_ok_and(|m| m.len() == 0)
                    || status.code() != Some(i32::from(exit))
                    || consumed != u64::from(row.expected.consumed)
                    || fs::read(&out).map_err(|e| e.to_string())? != row.accepted
                {
                    return Err(format!(
                        "controlled native report mismatch: {:?}, status={status:?}, consumed={consumed}",
                        row.case
                    ));
                }
                return Ok(());
            }
            Ok(None) if bounded && start.elapsed() < NATIVE_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(1));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("controlled native report failed or exceeded its bounds".into());
            }
        }
    }
}

fn validate_controlled(
    directory: &Path,
    fixture: &ModeledFixture<'_>,
) -> Result<LineReportArtifactReport, String> {
    let candidate =
        fs::canonicalize(directory.join("report-candidate")).map_err(|e| e.to_string())?;
    let expected_failures = fixture.cases.iter().filter(|c| c.first_error).count();
    let mut report = fixture.report.clone();
    for row in &fixture.cases {
        if read_candidate(&candidate)? != fixture.bytes {
            return Err("report candidate changed before controlled regression".into());
        }
        controlled_case(&candidate, directory, row)?;
        if read_candidate(&candidate)? != fixture.bytes {
            return Err("report candidate changed during controlled regression".into());
        }
        if row.first_error {
            report.native_initial_write_errors += 1;
        } else {
            report.native_complete_cases += 1;
        }
    }
    if report.native_complete_cases != NATIVE_CASES
        || report.native_initial_write_errors != expected_failures
        || read_candidate(&candidate)? != fixture.bytes
    {
        return Err("controlled report coverage incomplete or candidate changed".into());
    }
    Ok(report)
}

fn build_validated(
    proof: &LineReportStatusProof,
    output: &Path,
) -> Result<LineReportArtifactReport, String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = output.file_name().ok_or("report output must name a file")?;
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let fixture = tempfile::tempdir_in(&parent).map_err(|e| e.to_string())?;
    let (path, bytes) = build_private(proof, fixture.path())?;
    let modeled = validate_source_model(proof, &bytes)?;
    if read_candidate(&path)? != bytes {
        return Err("report candidate changed before controlled regression".into());
    }
    let report = validate_controlled(fixture.path(), &modeled)?;
    if read_candidate(&path)? != bytes {
        return Err("report candidate changed before publication".into());
    }
    // Atomic no-clobber publication of only the exact passing bytes.
    // No earlier validation error leaves a public output.
    fs::hard_link(&path, &output)
        .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
    Ok(report)
}

/// Build the bounded single-line report using one fixed standard-input and
/// standard-output profile. Every artifact is checked against finite
/// independent decoded and controlled native observations before atomic,
/// no-clobber publication. No caller-supplied symbols, schedules or objects.
pub fn build_line_report_elf(
    proof: &LineReportStatusProof,
    output: &Path,
) -> Result<LineReportArtifactReport, String> {
    build_validated(proof, output)
}

#[test]
fn private_report_model_matches_actual_source_and_bounded_write_reference() {
    let proof = source();
    let temporary = tempfile::tempdir().unwrap();
    let (path, bytes) = build_private(&proof, temporary.path()).unwrap();
    let rows = oracle_rows();
    let modeled = validate_oracle_model(&proof, &bytes, &rows).unwrap();
    assert_eq!(read_candidate(&path).unwrap(), bytes);
    // The entire exact candidate decoder/model gate must have succeeded
    // before any real process can observe these controlled fixtures.
    let actual = validate_controlled(temporary.path(), &modeled).unwrap();
    assert_eq!(actual.native_complete_cases, NATIVE_CASES);
    assert_eq!(actual.native_initial_write_errors, 13);
    assert_eq!(read_candidate(&path).unwrap(), bytes);
}

#[test]
fn public_report_uses_generic_active_extents_and_never_clobbers() {
    // One ordinary generic report profile, not an analyzer-specific
    // eligibility check. Its three real output extents exercise empty
    // output with nonzero backing, inactive padding, embedded zero bytes,
    // a full sixteen-byte write, status zero and highest nonreserved 254.
    let text = r#"
        struct Output {lo:u64, hi:u64, used:u64, status:u8}
        #[verified] fn main()->Output effects[Io] ensures{true} {
            let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
            let k:u8=io_read_line16(&mut a,&mut b,&mut c);
            if k==2 {return new Output {lo:18446744073709551615,hi:18446744073709551615,used:0,status:0};}
            if k==3 {return new Output {lo:0x004200004100005a,hi:0x010000ff00430000,used:16,status:254};}
            return new Output {lo:0xa5a5a5a5a5a5a55a,hi:18446744073709551615,used:1,status:42};
        }
    "#;
    let input = rable_mir::pure_line_output::lower_project(vec![rable_mir::RawModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_project_module(text).unwrap(),
    }])
    .unwrap();
    let proof = rable_logic::prove_line_report_status(
        rable_logic::verify_pure_line_output(&input).unwrap(),
    )
    .unwrap();
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("report");
    let report = build_line_report_elf(&proof, &output).unwrap();
    assert_eq!(
        report,
        LineReportArtifactReport {
            modeled_complete_cases: 1863,
            modeled_write_failures: 34,
            modeled_incomplete_writes: 17,
            modeled_helper_calls: 8 * (1863 + 34),
            native_complete_cases: 1838,
            native_initial_write_errors: 2,
            model_only_prefix_errors: 25,
        }
    );
    let bytes = read_candidate(&output).unwrap();
    assert!(build_line_report_elf(&proof, &output).is_err());
    assert_eq!(read_candidate(&output).unwrap(), bytes);
    let dangling = temporary.path().join("dangling");
    std::os::unix::fs::symlink(temporary.path().join("absent"), &dangling).unwrap();
    assert!(build_line_report_elf(&proof, &dangling).is_err());
    assert!(
        fs::symlink_metadata(&dangling)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(!temporary.path().join("absent").exists());

    // Verify literal expected bytes independent of the source reference on
    // the same published, already modeled artifact, with private fixtures.
    for (case, expected_bytes, status) in [
        (
            Schedule {
                data: vec![],
                end: ReadOutcome::Eof,
            },
            vec![],
            0,
        ),
        (
            Schedule {
                data: vec![b'X'; 17],
                end: ReadOutcome::Eof,
            },
            vec![
                0x5a, 0, 0, 0x41, 0, 0, 0x42, 0, 0, 0, 0x43, 0, 0xff, 0, 0, 1,
            ],
            254,
        ),
        (
            Schedule {
                data: vec![b'\n'],
                end: ReadOutcome::Eof,
            },
            vec![b'Z'],
            42,
        ),
    ] {
        let expected = expected(&proof, &case).unwrap();
        assert_eq!(expected.target().unwrap(), expected_bytes);
        assert_eq!(expected.status, status);
        // This artifact already passed the complete source/decoder gate in
        // build_line_report_elf, and is only observed on our private data.
        assert_eq!(read_candidate(&output).unwrap(), bytes);
        controlled_case(
            &output,
            temporary.path(),
            &ControlledCase {
                case,
                expected,
                accepted: expected_bytes,
                exit: status,
                first_error: false,
            },
        )
        .unwrap();
        assert_eq!(read_candidate(&output).unwrap(), bytes);
    }
}

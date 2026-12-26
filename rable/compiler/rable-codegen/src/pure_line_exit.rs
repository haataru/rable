//! Dedicated bounded single-line read-only native profile. Only the exact
//! compiler-owned candidate can pass the private proof/model/host gate.
use super::{buffer_link, freestanding, io_link, *};
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, condcodes::IntCC, types::I64};
use cranelift_module::FuncId;
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, RelocationTarget, read::elf::ElfFile64,
};
use rable_logic::{LineAbiObservation, LineExitProof};
use rable_mir::pure_line_io as profile;
use rable_semantics::{
    Stdin, bounded_line_reference::ReadOutcome, model_linux_pure_line_stdio_elf,
};
use std::io::{Read, Seek};
use std::path::PathBuf;
use std::time::{Duration, Instant};

const HELPER: &str = "rable_entry_scalar";
const READ: &str = "rable_io_read_byte";
const TRAP: TrapCode = TrapCode::unwrap_user(1);
const NATIVE_TIMEOUT: Duration = Duration::from_secs(5);
const MODEL_FUEL: u64 = 5_000_000;
const MAX_ELF_BYTES: usize = 16 * 1024 * 1024;
const CALLER_FRAME_LIMIT: u32 = 64 * 1024;

fn import(
    module: &mut ObjectModule,
    name: &str,
    params: usize,
    returns: usize,
) -> Result<FuncId, String> {
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.params = vec![ir::AbiParam::new(I64); params];
    sig.returns = vec![ir::AbiParam::new(I64); returns];
    module
        .declare_function(name, Linkage::Import, &sig)
        .map_err(|e| e.to_string())
}

fn check_equal(b: &mut FunctionBuilder<'_>, word: Value, expected: i64) {
    let ok = b.ins().icmp_imm(IntCC::Equal, word, expected);
    b.ins().trapz(ok, TRAP);
}

fn terminal(
    b: &mut FunctionBuilder<'_>,
    done: ir::Block,
    lo: Value,
    hi: Value,
    used: u8,
    kind: Value,
) {
    let used = b.ins().iconst(I64, i64::from(used));
    b.ins().jump(done, &[lo, hi, used, kind]);
}

/// The only reads are the 17 acyclic stages. At stage i, precisely i
/// non-LF bytes have been stored into zero-initialized disjoint octets.
/// Stages 0..15 append the next non-LF byte into its vacant octet; stage 16
/// cannot append or continue. All terminal branches preserve the exact
/// prefix. No run-time index, address or variable shift is accepted.
fn framed_line(b: &mut FunctionBuilder<'_>, read: ir::FuncRef) -> Result<Vec<Value>, String> {
    let start = b.create_block();
    framed_line_from(b, read, start)
}

// The same exact finite framing graph, optionally entered from a
// compiler-owned block in the private repeated model test.
fn framed_line_from(
    b: &mut FunctionBuilder<'_>,
    read: ir::FuncRef,
    start: ir::Block,
) -> Result<Vec<Value>, String> {
    let mut stages = Vec::new();
    for _ in 0..profile::MAX_READS {
        let block = b.create_block();
        b.append_block_param(block, I64);
        b.append_block_param(block, I64);
        stages.push(block);
    }
    let done = b.create_block();
    for _ in 0..4 {
        b.append_block_param(done, I64);
    }
    b.switch_to_block(start);
    let zero = b.ins().iconst(I64, 0);
    b.ins().jump(stages[0], &[zero, zero]);

    for (i, &stage) in stages.iter().enumerate() {
        let i = u8::try_from(i).map_err(|_| "invalid line read stage")?;
        b.switch_to_block(stage);
        let lo = b.block_params(stage)[0];
        let hi = b.block_params(stage)[1];
        let call = b.ins().call(read, &[]);
        let word = b.inst_results(call)[0];
        let valid = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, word, 257);
        b.ins().trapz(valid, TRAP);
        let is_data = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, word, 255);
        let data = b.create_block();
        let other = b.create_block();
        b.ins().brif(is_data, data, &[], other, &[]);

        b.switch_to_block(other);
        let eof = b.ins().icmp_imm(IntCC::Equal, word, 256);
        let eof_kind = b.ins().iconst(
            I64,
            i64::from(if i == 0 {
                profile::EMPTY_EOF
            } else {
                profile::PARTIAL_EOF
            }),
        );
        let error_kind = b.ins().iconst(I64, i64::from(profile::READ_ERROR));
        let kind = b.ins().select(eof, eof_kind, error_kind);
        terminal(b, done, lo, hi, i, kind);

        b.switch_to_block(data);
        let lf = b.ins().icmp_imm(IntCC::Equal, word, 10);
        let delimiter = b.create_block();
        let non_lf = b.create_block();
        b.ins().brif(lf, delimiter, &[], non_lf, &[]);
        b.switch_to_block(delimiter);
        let kind = b.ins().iconst(I64, i64::from(profile::LF));
        terminal(b, done, lo, hi, i, kind);

        b.switch_to_block(non_lf);
        if i == profile::CAPACITY {
            let kind = b.ins().iconst(I64, i64::from(profile::OVERLONG));
            terminal(b, done, lo, hi, i, kind);
        } else {
            // word is proven <=255 by the data edge, and the known shift
            // is one of 0,8,...56. It touches exactly one vacant octet.
            let shift = i64::from((i % 8) * 8);
            let octet = if shift == 0 {
                word
            } else {
                b.ins().ishl_imm(word, shift)
            };
            let (lo, hi) = if i < 8 {
                (b.ins().bor(lo, octet), hi)
            } else {
                (lo, b.ins().bor(hi, octet))
            };
            b.ins().jump(stages[usize::from(i + 1)], &[lo, hi]);
        }
    }

    b.switch_to_block(done);
    Ok(b.block_params(done).to_vec())
}

fn caller_object() -> Result<Vec<u8>, String> {
    if profile::CAPACITY != 16 || profile::MAX_READS != 17 {
        return Err("unsupported fixed line framing capacity".into());
    }
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-pure-line-exit", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let read = import(&mut module, READ, 0, 1)?;
    let helper = import(&mut module, HELPER, 5, 2)?;
    let mut ctx = module.make_context();
    ctx.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    ctx.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &ctx.func.signature)
        .map_err(|e| e.to_string())?;
    let read = module.declare_func_in_func(read, &mut ctx.func);
    let helper = module.declare_func_in_func(helper, &mut ctx.func);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let args = framed_line(&mut b, read)?;
    let [lo, hi, used, kind] = args.as_slice() else {
        return Err("invalid terminal line tuple".into());
    };
    let inspect = b.ins().iconst(I64, 1);
    let query_call = b.ins().call(helper, &[*lo, *hi, *used, *kind, inspect]);
    let query = b.inst_results(query_call).to_vec();
    let [status, value] = query.as_slice() else {
        return Err("invalid scalar query ABI".into());
    };
    check_equal(&mut b, *status, 0);
    check_equal(&mut b, *value, 1);
    let inspect = b.ins().iconst(I64, 0);
    let value_call = b.ins().call(helper, &[*lo, *hi, *used, *kind, inspect]);
    let result = b.inst_results(value_call).to_vec();
    let [status, value] = result.as_slice() else {
        return Err("invalid scalar value ABI".into());
    };
    check_equal(&mut b, *status, 0);
    // Defense in depth: the separate pure proof establishes this bound.
    // The full returned value is passed to the existing exit wrapper.
    let small = b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, *value, 255);
    b.ins().trapz(small, TRAP);
    b.ins().return_(&[*value]);
    b.seal_all_blocks();
    b.finalize();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut ctx)
        .map_err(|e| e.to_string())?;
    if ctx
        .compiled_code()
        .ok_or("missing line caller code")?
        .frame_size
        > CALLER_FRAME_LIMIT
    {
        return Err("line caller frame exceeds budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(&bytes, &[READ, HELPER].into(), &["rable_main"].into())?;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes)
        .map_err(|e| e.to_string())?;
    let relocations = |name| {
        file.sections()
            .flat_map(|section| section.relocations())
            .filter(|(_, relocation)| {
                if let RelocationTarget::Symbol(id) = relocation.target() {
                    file.symbol_by_index(id)
                        .is_ok_and(|symbol| symbol.name() == Ok(name))
                } else {
                    false
                }
            })
            .count()
    };
    if relocations(READ) != usize::from(profile::MAX_READS) || relocations(HELPER) != 2 {
        return Err(
            "line caller relocation count differs from fixed acyclic framing and two helper calls"
                .into(),
        );
    }
    Ok(bytes)
}

fn helper_object(proof: &LineExitProof) -> Result<Vec<u8>, String> {
    let ordinary = proof.checked_ordinary()?;
    let graph = ordinary.program();
    let selected = proof.abi().plan().checked_entry()?;
    if graph.functions.get(proof.abi().plan().entry_index()) != Some(selected) {
        return Err("line helper identity or ABI mismatch".into());
    }
    let bytes = object_for_graph(
        graph,
        graph_for_entry(graph, selected, false)?,
        NativeTarget::ScalarFreestanding,
        |name, id| ordinary.check_proved(name, id),
        |name, id| ordinary.block_unreachable(name, id),
    )?;
    freestanding::validate_scalar(&bytes)?;
    Ok(bytes)
}

fn read_candidate(path: &Path) -> Result<Vec<u8>, String> {
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let metadata = file.metadata().map_err(|e| e.to_string())?;
    if !metadata.is_file() || metadata.len() > MAX_ELF_BYTES as u64 {
        return Err("candidate outside the finite ELF validation budget".into());
    }
    let mut bytes = Vec::new();
    file.take((MAX_ELF_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > MAX_ELF_BYTES {
        return Err("candidate outside the finite ELF validation budget".into());
    }
    Ok(bytes)
}

fn build_private(proof: &LineExitProof, directory: &Path) -> Result<(PathBuf, Vec<u8>), String> {
    let output = directory.join("line-candidate");
    let caller = caller_object()?;
    let helper = helper_object(proof)?;
    // Existing bounded byte runtime; caller imports only its fixed read
    // entry. The unused write stub is not reachable in this profile.
    let runtime = io_link::compile_runtime()?;
    link_parts_with_helper(&caller, None, Some(&runtime), Some(&helper), &output)?;
    let bytes = read_candidate(&output)?;
    Ok((output, bytes))
}

/// The supported read schedule corpus is fixed by the compiler; it is
/// independent of the source being built and contains no trusted outcomes.
const SCHEDULES: &str = include_str!("line_schedules.tsv");
const MODEL_CASES: usize = 1863;
const MODEL_ONLY_CASES: usize = 25;
const NATIVE_CASES: usize = MODEL_CASES - MODEL_ONLY_CASES;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Schedule {
    data: Vec<u8>,
    end: ReadOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Observation {
    kind: u8,
    lo: u64,
    hi: u64,
    used: u8,
    attempts: u8,
    consumed: u8,
    exit: u8,
}

impl Observation {
    // A real seekable descriptor cannot reliably produce EIO after an
    // earlier successful prefix read. Keep these cases model-only. Initial
    // error is tested on a write-only private fixture.
    fn model_only(self) -> bool {
        self.kind == profile::READ_ERROR && self.used != 0
    }
}

fn schedule(hex: &str, end: &str) -> Result<Schedule, String> {
    if hex.len() > 4096
        || !hex.len().is_multiple_of(2)
        || !hex.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("invalid fixed line corpus byte sequence".into());
    }
    let data = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let end = match end {
        "eof" => ReadOutcome::Eof,
        "error" => ReadOutcome::Error,
        _ => return Err("invalid fixed line corpus terminal".into()),
    };
    Ok(Schedule { data, end })
}

fn schedules() -> Result<Vec<Schedule>, String> {
    let mut cases = Vec::new();
    for row in SCHEDULES.lines() {
        let (hex, end) = row.split_once('\t').ok_or("invalid fixed corpus row")?;
        cases.push(schedule(hex, end)?);
        if cases.len() > MODEL_CASES {
            return Err("fixed line corpus exceeded its case count".into());
        }
    }
    if cases.len() != MODEL_CASES {
        return Err("fixed line corpus changed its case count".into());
    }
    Ok(cases)
}

fn decoded_case(
    proof: &LineExitProof,
    bytes: &[u8],
    helper_entry: u64,
    case: &Schedule,
) -> Result<Observation, String> {
    let replies: Vec<_> = case
        .data
        .iter()
        .copied()
        .map(ReadOutcome::Byte)
        .chain([case.end])
        .collect();
    let result = proof
        .source()
        .interpret(&replies)
        .map_err(|e| format!("source line reference: {e:?}"))?;
    let o = result.observation;
    let exit = u8::try_from(result.result).map_err(|_| "source line exit was not bounded")?;
    if o.unused != &replies[usize::from(o.attempts)..] {
        return Err("source line reference changed its unused response suffix".into());
    }
    let tuple = [o.lo, o.hi, u64::from(o.used), u64::from(o.kind.code())];
    if proof.abi().evaluate_words(tuple)? != LineAbiObservation::Value(result.result) {
        return Err("pure scalar ABI observation differs from original source".into());
    }
    let scheduled: Vec<_> = replies
        .iter()
        .map(|r| match r {
            ReadOutcome::Byte(n) => Stdin::Byte(*n),
            ReadOutcome::Eof => Stdin::Eof,
            ReadOutcome::Error => Stdin::Error,
        })
        .collect();
    let model = model_linux_pure_line_stdio_elf(bytes, MODEL_FUEL, &scheduled)
        .map_err(|e| format!("decoded line fixture {case:?}: {e}"))?;
    if model.stream.reads != scheduled[..usize::from(o.attempts)]
        || model.stream.elf.exit_arg != result.result
        || model.stream.elf.exit != exit
        || model.helper_entry != helper_entry
    {
        return Err(format!(
            "decoded line observation mismatch: {case:?} versus {model:?}"
        ));
    }
    for (i, call) in model.calls.iter().enumerate() {
        if [call.lo, call.hi, call.used, call.kind] != tuple
            || call.inspect != u64::from(i == 0)
            || call.status != 0
            || call.value != if i == 0 { 1 } else { result.result }
        {
            return Err(format!(
                "decoded line scalar call mismatch: {case:?} versus {call:?}"
            ));
        }
    }
    Ok(Observation {
        kind: o.kind.code(),
        lo: o.lo,
        hi: o.hi,
        used: o.used,
        attempts: o.attempts,
        consumed: o.consumed,
        exit,
    })
}

fn native_case(
    candidate: &Path,
    directory: &Path,
    case: &Schedule,
    observation: Observation,
) -> Result<(), String> {
    let path = directory.join("stdin");
    let out = directory.join("stdout");
    let err = directory.join("stderr");
    fs::write(&path, &case.data).map_err(|e| e.to_string())?;
    fs::write(&out, []).map_err(|e| e.to_string())?;
    fs::write(&err, []).map_err(|e| e.to_string())?;
    let mut input = if observation.kind == profile::READ_ERROR {
        fs::OpenOptions::new().write(true).open(&path)
    } else {
        fs::File::open(&path)
    }
    .map_err(|e| e.to_string())?;
    let mut child = Command::new(candidate)
        .env_clear()
        .current_dir(directory)
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(
            fs::OpenOptions::new()
                .write(true)
                .open(&out)
                .map_err(|e| e.to_string())?,
        )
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
        let silent = fs::metadata(&out).is_ok_and(|m| m.len() == 0)
            && fs::metadata(&err).is_ok_and(|m| m.len() == 0);
        match child.try_wait() {
            Ok(Some(status)) if silent => {
                let consumed = input.stream_position().map_err(|e| e.to_string())?;
                let silent = fs::metadata(&out).is_ok_and(|m| m.len() == 0)
                    && fs::metadata(&err).is_ok_and(|m| m.len() == 0);
                if !silent
                    || status.code() != Some(i32::from(observation.exit))
                    || consumed != u64::from(observation.consumed)
                {
                    return Err(format!(
                        "controlled native line mismatch: {case:?}, exit={status:?}, consumed={consumed}"
                    ));
                }
                return Ok(());
            }
            Ok(None) if silent && start.elapsed() < NATIVE_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("controlled native line failed or exceeded its bounds".into());
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineExitArtifactReport {
    pub modeled_cases: usize,
    pub native_cases: usize,
    pub modeled_helper_calls: usize,
    pub model_only_prefix_errors: usize,
}

/// The gate obtains both expectations and actual observations from the
/// exact bound proof/ABI/decoder. The test corpus has no result table.
fn build_validated(
    proof: &LineExitProof,
    output: &Path,
) -> Result<(LineExitArtifactReport, Vec<Observation>), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = output.file_name().ok_or("line output must name a file")?;
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let fixture = tempfile::tempdir_in(&parent).map_err(|e| e.to_string())?;
    let (path, bytes) = build_private(proof, fixture.path())?;
    let helper_entry = super::pure_byte_io::helper_entry(&bytes)?;
    if model_linux_pure_line_stdio_elf(&bytes, MODEL_FUEL, &[]).is_ok()
        || model_linux_pure_line_stdio_elf(&bytes, MODEL_FUEL, &[Stdin::Byte(b'X')]).is_ok()
    {
        return Err("line decoder unexpectedly completed an incomplete trajectory".into());
    }
    let cases = schedules()?;
    let mut observations = Vec::with_capacity(cases.len());
    let mut kinds = BTreeSet::new();
    // Absolutely no host execution until all decoded cases pass.
    for (index, case) in cases.iter().enumerate() {
        let observation = decoded_case(proof, &bytes, helper_entry, case)
            .map_err(|e| format!("decoded line case {} failed: {e}", index + 1))?;
        kinds.insert(observation.kind);
        observations.push(observation);
    }
    let modeled_only = observations.iter().filter(|o| o.model_only()).count();
    if observations.len() != MODEL_CASES
        || modeled_only != MODEL_ONLY_CASES
        || kinds
            != [
                profile::LF,
                profile::PARTIAL_EOF,
                profile::EMPTY_EOF,
                profile::OVERLONG,
                profile::READ_ERROR,
            ]
            .into()
    {
        return Err("bounded line decoded corpus coverage incomplete".into());
    }
    let candidate = fs::canonicalize(&path).map_err(|e| e.to_string())?;
    let mut native_cases = 0;
    for (index, (case, observation)) in cases.iter().zip(&observations).enumerate() {
        if observation.model_only() {
            continue;
        }
        if read_candidate(&candidate)? != bytes {
            return Err("line candidate changed before native validation".into());
        }
        native_case(&candidate, fixture.path(), case, *observation)
            .map_err(|e| format!("native line case {} failed: {e}", index + 1))?;
        if read_candidate(&candidate)? != bytes {
            return Err("line candidate changed during native validation".into());
        }
        native_cases += 1;
    }
    if native_cases != NATIVE_CASES || read_candidate(&candidate)? != bytes {
        return Err("line candidate changed or native validation incomplete".into());
    }
    // Same filesystem, atomic no-clobber publication of the exact checked
    // bytes. All temporary fixtures are scoped to this private directory.
    fs::hard_link(&candidate, &output)
        .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
    Ok((
        LineExitArtifactReport {
            modeled_cases: observations.len(),
            native_cases,
            modeled_helper_calls: observations.len() * 2,
            model_only_prefix_errors: modeled_only,
        },
        observations,
    ))
}

/// Build one bounded LF-framed line reader with a proved compact exit
/// result. Every artifact is validated on the fixed finite corpus before
/// atomic no-clobber publication. No caller-supplied schedules or objects.
pub fn build_line_stdio_elf(
    proof: &LineExitProof,
    output: &Path,
) -> Result<LineExitArtifactReport, String> {
    build_validated(proof, output).map(|(report, _)| report)
}

#[cfg(test)]
fn compact_source() -> LineExitProof {
    use rable_mir::RawModuleUnit;
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let mut units = Vec::new();
    let mut offset = 0;
    for (name, root) in [
        ("temperature_line_compact_stdio", true),
        ("outcome", false),
        ("temperature_token", false),
        ("temperature_line", false),
        ("temperature_line_transport", false),
        ("temperature_excursions", false),
        ("temperature_line_compact", false),
    ] {
        let text = fs::read_to_string(library.join(format!("{name}.rb"))).unwrap();
        units.push(RawModuleUnit {
            path: if root { vec![] } else { vec![name.into()] },
            offset,
            file: rable_syntax::parse_project_module(&text).unwrap(),
        });
        offset += text.len() + 1;
    }
    let plan = rable_mir::pure_line_io::lower_project(units).unwrap();
    let proof = rable_logic::verify_pure_line_io(&plan).unwrap();
    rable_logic::prove_line_exit(proof).unwrap()
}

#[cfg(test)]
fn oracle_cases() -> Result<Vec<(Schedule, Observation)>, String> {
    // Independent compact-app expectations are used only by the regression,
    // never by the production build gate. The generator is repository-owned.
    let integration = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/integration");
    let script = r#"
from temperature_line_compact_cases import corpus, oracle, self_test, MAPPING, KIND_CODE
cases=corpus()
self_test(cases)
for case in cases:
    o=oracle(case)
    code=o.status
    if code is None:
        code=50001 if o.kind=="empty_eof" else 50002
    print(case.data.hex(), case.terminal, KIND_CODE[o.kind], o.lo, o.hi, o.used,
          o.attempts, o.consumed, MAPPING[code], sep="\t")
"#;
    let result = Command::new("python3")
        .current_dir(integration)
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .args(["-c", script])
        .output()
        .map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "independent line corpus failed: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    let text = std::str::from_utf8(&result.stdout).map_err(|e| e.to_string())?;
    let mut cases = Vec::new();
    for row in text.lines() {
        let [hex, end, kind, lo, hi, used, attempts, consumed, exit]: [&str; 9] = row
            .split('\t')
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| "invalid independent corpus row")?;
        let narrow = |s: &str| s.parse::<u8>().map_err(|e| e.to_string());
        cases.push((
            schedule(hex, end)?,
            Observation {
                kind: narrow(kind)?,
                lo: lo.parse::<u64>().map_err(|e| e.to_string())?,
                hi: hi.parse::<u64>().map_err(|e| e.to_string())?,
                used: narrow(used)?,
                attempts: narrow(attempts)?,
                consumed: narrow(consumed)?,
                exit: narrow(exit)?,
            },
        ));
    }
    Ok(cases)
}

#[test]
fn compact_line_build_matches_all_independent_decoded_and_controlled_cases() {
    let expected = oracle_cases().unwrap();
    let fixed = schedules().unwrap();
    assert_eq!(fixed.len(), expected.len());
    assert!(fixed.iter().zip(&expected).all(|(a, (b, _))| a == b));
    let proof = compact_source();
    let fixture = tempfile::tempdir().unwrap();
    let output = fixture.path().join("compact");
    let (report, actual) = build_validated(&proof, &output).unwrap();
    assert_eq!(
        report,
        LineExitArtifactReport {
            modeled_cases: MODEL_CASES,
            native_cases: NATIVE_CASES,
            modeled_helper_calls: MODEL_CASES * 2,
            model_only_prefix_errors: MODEL_ONLY_CASES,
        }
    );
    assert_eq!(actual.len(), expected.len());
    for (index, (got, (_, want))) in actual.iter().zip(&expected).enumerate() {
        assert_eq!(got, want, "independent oracle mismatch at case {index}");
    }
    let bytes = read_candidate(&output).unwrap();
    assert!(build_line_stdio_elf(&proof, &output).is_err());
    assert_eq!(read_candidate(&output).unwrap(), bytes);
    eprintln!(
        "PASS {} decoded cases, {} controlled Linux cases, {} model-only prefix errors; exact ELF published",
        report.modeled_cases, report.native_cases, report.model_only_prefix_errors
    );
}

#[path = "pure_line_report.rs"]
mod report;
pub use report::{LineReportArtifactReport, build_line_report_elf};

#[path = "private_stream_candidate.rs"]
mod private_stream_candidate;
pub use private_stream_candidate::{StreamReportArtifactReport, build_stream_report_elf};

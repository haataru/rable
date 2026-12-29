//! Private backend for the exact sealed FilePrefixComposite. The separate
//! production gate is the only public checked build route.
//! The existing read-only file and buffer runtime is unchanged. The caller
//! may invoke only its own proof-bound ordinary scalar continuation after
//! the actual checked acquisition's successful close and owner cleanup.
use super::file_acquisition_lower::{
    AcquisitionLayout, PATH, exact_buffer, integer, live_file, open_checked, read_checked,
    require_equal, reserve_exact,
};
use super::*;
use cranelift_module::FuncId;
use cranelift_object::object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationKind,
    RelocationTarget, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::file_prefix_composite::VerifiedFilePrefixComposite;
use rable_mir::{
    file_prefix::{self, FilePrefixExit, FilePrefixOp, FilePrefixPlan, MAX_PREFIX_BYTES},
    file_validator::FileValidatorOp,
    pure_prefix_continuation::MAX_APPLICATION_STATUS,
};
#[cfg(test)]
use rable_semantics::{
    ElfFilePrefixCompositeObservation, FilePrefixCompositePolicy,
    model_closed_file_prefix_composite_elf,
};
#[cfg(test)]
use std::os::unix::fs::{MetadataExt, PermissionsExt};

const FUEL: u64 = 5_000_000;
const MAX_IMAGE: u64 = 16 * 1024 * 1024;
const HELPER: &str = "rable_entry_scalar";

fn check(proof: &VerifiedFilePrefixComposite) -> Result<&FilePrefixPlan, String> {
    let source = proof.source();
    source
        .recheck()
        .map_err(|why| format!("file prefix source binding: {why:?}"))?;
    let plan = proof.acquisition().plan();
    file_prefix::check(plan).map_err(|why| format!("file prefix graph differs: {why:?}"))?;
    if plan != source.acquisition().plan()
        || proof.continuation().plan() != source.continuation()
        || plan.path.as_slice() != PATH
        || plan.limit > MAX_PREFIX_BYTES
        || proof.continuation().plan().limit() != plan.limit
        || proof.acquisition().max_read_requests() != plan.limit + 1
        || proof.cases().len() != if plan.limit == 0 { 10 } else { 16 }
    {
        return Err("unsupported exact private composed file prefix profile".into());
    }
    Ok(plan)
}

// The exact acquisition proof establishes this operation only after EOF,
// before consuming close and the two drops. Lower the actual initialized
// bytes via the existing checked buffer read, not a file read, synthetic
// prefix or pointer. The two independent Copy lanes begin at zero; each
// static index contributes its one disjoint little-endian octet only when
// the actual initialized extent includes it.
fn snapshot(
    lower: &mut Lower<'_, '_>,
    plan: &FilePrefixPlan,
    block: usize,
    owner: usize,
    lo: usize,
    hi: usize,
    used: usize,
) -> Result<(), String> {
    let i = &plan.ids;
    if block != plan.cutpoints.snapshot
        || owner != i.main
        || (lo, hi, used) != (plan.copy.lo, plan.copy.hi, plan.copy.used)
    {
        return Err("file prefix snapshot binding differs".into());
    }
    let complete = lower.get(i.complete);
    let eof = lower.eq(complete, 1);
    lower.require(eof);
    let file = lower.get(i.file);
    live_file(lower, file);
    let total = lower.get(i.total);
    let extent = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, total, plan.limit as i64);
    lower.require(extent);
    let token = lower.get(owner);
    let probe = lower.get(i.probe);
    let distinct = lower.b.ins().icmp(IntCC::NotEqual, token, probe);
    lower.require(distinct);
    exact_buffer(lower, owner, plan.limit, total);
    let zero = integer(lower, 0);
    exact_buffer(lower, i.probe, 1, zero);

    lower.put(used, total);
    lower.put(lo, zero);
    lower.put(hi, zero);
    for index in 0..plan.limit {
        let active = lower
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedGreaterThan, total, index as i64);
        lower.either(
            active,
            |s| {
                let index_word = integer(s, index);
                let octet = s.call(READ, &[token, index_word]);
                let byte =
                    s.b.ins()
                        .icmp_imm(IntCC::UnsignedLessThanOrEqual, octet, 255);
                s.require(byte);
                let shift = ((index % 8) * 8) as i64;
                let weighted = if shift == 0 {
                    octet
                } else {
                    s.b.ins().ishl_imm(octet, shift)
                };
                let lane = if index < 8 { lo } else { hi };
                let prior = s.get(lane);
                let combined = s.b.ins().bor(prior, weighted);
                s.put(lane, combined);
            },
            |_| {},
        );
    }
    exact_buffer(lower, owner, plan.limit, total);
    exact_buffer(lower, i.probe, 1, zero);
    Ok(())
}

fn ready(
    lower: &mut Lower<'_, '_>,
    plan: &FilePrefixPlan,
    block: usize,
    lo: usize,
    hi: usize,
    used: usize,
    helper: FuncId,
) -> Result<(), String> {
    if block != plan.cutpoints.ready
        || (lo, hi, used) != (plan.copy.lo, plan.copy.hi, plan.copy.used)
    {
        return Err("file prefix Ready binding differs".into());
    }
    let i = &plan.ids;
    for id in [i.path, i.main, i.probe, i.file, i.primary] {
        let value = lower.get(id);
        let empty = lower.eq(value, 0);
        lower.require(empty);
    }
    for id in [i.complete, i.closed, i.ready] {
        let value = lower.get(id);
        let yes = lower.eq(value, 1);
        lower.require(yes);
    }
    let extent = lower.get(used);
    let within = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, extent, plan.limit as i64);
    lower.require(within);
    let total = lower.get(i.total);
    require_equal(lower, extent, total);
    let words = [lower.get(lo), lower.get(hi), extent];
    // This is the single existing scalar ABI invocation on Ready. Its
    // proof-owned precondition was discharged by the exact immutable
    // acquisition witness and is checked again by the caller above.
    let reference = lower.module.declare_func_in_func(helper, lower.b.func);
    // Exact companion in the same static image, never an indirect or
    // externally supplied function pointer.
    lower.b.func.dfg.ext_funcs[reference].colocated = true;
    let call = lower.b.ins().call(reference, &words);
    let results = lower.b.inst_results(call);
    let [status, value] = results else {
        return Err("file prefix helper ABI differs".into());
    };
    let (status, value) = (*status, *value);
    let ok = lower.eq(status, 0);
    lower.require(ok);
    let app = lower.b.ins().icmp_imm(
        IntCC::UnsignedLessThanOrEqual,
        value,
        i64::from(MAX_APPLICATION_STATUS),
    );
    lower.require(app);
    lower.b.ins().return_(&[value]);
    Ok(())
}

fn caller_object(plan: &FilePrefixPlan) -> Result<(Vec<u8>, Vec<TextBinding>), String> {
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-file-prefix", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut imports = vec![
        NEW, PUSH, LEN, CAP, RELEASE, FILE_OPEN, FILE_READ, FILE_CLOSE, PATH_VALID,
    ];
    if plan.limit > 0 {
        imports.push(READ);
    }
    let mut functions = [None; FUNCTION_COUNT];
    for &i in &imports {
        let (name, nargs) = runtime_function(i);
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); nargs];
        sig.returns.push(ir::AbiParam::new(I64));
        functions[i] = Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.params = vec![ir::AbiParam::new(I64); 3];
    sig.returns = vec![ir::AbiParam::new(I64); 2];
    let helper = module
        .declare_function(HELPER, Linkage::Import, &sig)
        .map_err(|e| e.to_string())?;
    let mut context = module.make_context();
    context.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    context.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &context.func.signature)
        .map_err(|e| e.to_string())?;
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut fctx);
    let blocks: Vec<_> = plan.blocks.iter().map(|_| b.create_block()).collect();
    for id in 0..plan.locals.len() {
        b.declare_var(Variable::from_u32(id as u32), I64);
    }
    let mut lower = Lower {
        b,
        module: &mut module,
        functions,
    };
    let layout = AcquisitionLayout::prefix(plan);
    for (id, block) in plan.blocks.iter().enumerate() {
        lower.b.switch_to_block(blocks[id]);
        for op in &block.ops {
            match op {
                FilePrefixOp::SnapshotPrefix {
                    owner,
                    lo,
                    hi,
                    used,
                } => {
                    snapshot(&mut lower, plan, id, *owner, *lo, *hi, *used)?;
                }
                FilePrefixOp::Acquisition(FileValidatorOp::Base(
                    op @ (Op::Empty { .. }
                    | Op::Assign { .. }
                    | Op::Eq { .. }
                    | Op::Push { .. }
                    | Op::PathValid { .. }
                    | Op::Drop { .. }),
                )) => lower.op(op)?,
                FilePrefixOp::Acquisition(FileValidatorOp::Base(Op::ReserveTo {
                    owner,
                    capacity,
                    success,
                })) => {
                    let i = &plan.ids;
                    let want = if *owner == i.path {
                        PATH.len() as u64
                    } else if *owner == i.main {
                        plan.limit
                    } else if *owner == i.probe {
                        1
                    } else {
                        return Err("unbound prefix reservation role".into());
                    };
                    if *capacity != Operand::U64(want) || want > MAX_PREFIX_BYTES {
                        return Err("file prefix reserve extent differs".into());
                    }
                    reserve_exact(&mut lower, *owner, *capacity, *success)?;
                }
                FilePrefixOp::Acquisition(FileValidatorOp::Base(op @ Op::FileReadInto { .. })) => {
                    read_checked(&mut lower, &layout, id, op)?;
                }
                FilePrefixOp::Acquisition(FileValidatorOp::Base(
                    op @ Op::FileClose { file, .. },
                )) => {
                    if *file != plan.ids.file {
                        return Err("file prefix close role differs".into());
                    }
                    let token = lower.get(*file);
                    live_file(&mut lower, token);
                    lower.op(op)?;
                }
                FilePrefixOp::Acquisition(FileValidatorOp::LtU64 { dest, left, right }) => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let cmp = lower.b.ins().icmp(IntCC::UnsignedLessThan, lhs, rhs);
                    lower.put_bool(*dest, cmp);
                }
                FilePrefixOp::Acquisition(FileValidatorOp::CheckedSubU64 { dest, left, right }) => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let ok = lower
                        .b
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, lhs, rhs);
                    lower.require(ok);
                    let value = lower.b.ins().isub(lhs, rhs);
                    lower.put(*dest, value);
                }
                FilePrefixOp::Acquisition(FileValidatorOp::CheckedAddU64 { dest, left, right }) => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let value = lower.b.ins().iadd(lhs, rhs);
                    let ok = lower
                        .b
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, value, lhs);
                    lower.require(ok);
                    lower.put(*dest, value);
                }
                _ => return Err("unsupported acquisition operation in exact prefix caller".into()),
            }
        }
        match block.exit {
            FilePrefixExit::Goto(next) => {
                lower.b.ins().jump(blocks[next], &[]);
            }
            FilePrefixExit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let condition = lower.value(condition);
                let canonical =
                    lower
                        .b
                        .ins()
                        .icmp_imm(IntCC::UnsignedLessThanOrEqual, condition, 1);
                lower.require(canonical);
                lower
                    .b
                    .ins()
                    .brif(condition, blocks[then_block], &[], blocks[else_block], &[]);
            }
            FilePrefixExit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => {
                open_checked(
                    &mut lower,
                    &layout,
                    path,
                    file,
                    error,
                    blocks[ok_block],
                    blocks[err_block],
                )?;
            }
            FilePrefixExit::Ready { lo, hi, used } => {
                ready(&mut lower, plan, id, lo, hi, used, helper)?
            }
            FilePrefixExit::Failed { code } => {
                let code = lower.value(code);
                let min = lower
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedGreaterThanOrEqual, code, 2);
                let max = lower
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedLessThanOrEqual, code, 7);
                let valid = lower.b.ins().band(min, max);
                lower.require(valid);
                let tagged = lower.b.ins().iadd_imm(code, 128);
                lower.b.ins().return_(&[tagged]);
            }
        }
    }
    // Every reference in this caller is one of its exact fixed runtime
    // imports or its proof-bound scalar companion. All are linked into the
    // same static candidate; select direct near-call relocations rather
    // than allowing an indirect imported-address sequence. The shared
    // Lower::call/legacy validator remains untouched.
    for (_, reference) in lower.b.func.dfg.ext_funcs.iter_mut() {
        reference.colocated = true;
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    context.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    if context
        .compiled_code()
        .ok_or("missing prefix caller code")?
        .frame_size
        > 64 * 1024
    {
        return Err("file prefix caller frame exceeds budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let imports: BTreeSet<_> = imports
        .into_iter()
        .map(|id| runtime_function(id).0)
        .chain([HELPER])
        .collect();
    buffer_link::validate_object(&bytes, &imports, &["rable_main"].into())?;
    let targets = imports.into_iter().map(str::to_owned).collect();
    let text = capture_text(&bytes, &[("rable_main".to_owned(), true)].into(), &targets)?;
    let calls = &text.first().ok_or("missing captured prefix caller")?.calls;
    let count = |symbol| calls.iter().filter(|call| call.target == symbol).count();
    let reads = count(runtime_function(FILE_READ).0);
    if count(HELPER) != 1
        || count(runtime_function(READ).0) != plan.limit as usize
        || (plan.limit == 0 && !(1..=2).contains(&reads))
        || (plan.limit != 0 && reads != 2)
    {
        return Err("prefix caller snapshot/read/helper site count differs".into());
    }
    Ok((bytes, text))
}

fn helper_object(
    proof: &VerifiedFilePrefixComposite,
) -> Result<(Vec<u8>, Vec<TextBinding>), String> {
    let abi = proof.private_abi()?;
    let program = abi.program();
    let entries = abi.entries();
    if program.functions.get(abi.wrapper_index()) != Some(entries.wrapper)
        || program.functions.get(abi.helper_index()) != Some(entries.helper)
        || abi.limit() != proof.acquisition().plan().limit
    {
        return Err("file prefix private ABI identity differs".into());
    }
    // Existing internal ordinary scalar wrapper path, not the public scalar
    // selector (whose required empty/literal-true preconditions remain
    // unchanged). The sealed private ABI exposes no ordinary token.
    let graph = graph_for_entry(program, entries.wrapper, true)?;
    let mut names: BTreeMap<_, _> = graph
        .reachable
        .iter()
        .map(|&index| (format!("rable_fn_{index}"), false))
        .collect();
    names.insert(HELPER.to_owned(), true);
    let targets = names
        .iter()
        .filter_map(|(name, &global)| (!global).then_some(name.clone()))
        .collect();
    let bytes = object_for_graph(
        program,
        graph,
        NativeTarget::ScalarFreestanding,
        |name, id| abi.check_proved(name, id),
        |name, block| abi.block_unreachable(name, block),
    )?;
    freestanding::validate_scalar(&bytes)?;
    let text = capture_text(&bytes, &names, &targets)?;
    Ok((bytes, text))
}

// Capture exact compiler-defined text extents, allowing only known direct
// call displacements to be relocated. No arbitrary symbol/address or
// outside object can be supplied by a fixture caller.
struct CallBinding {
    offset: usize, // displacement offset within the exact function
    target: String,
}
pub(super) struct TextBinding {
    name: String,
    global: bool,
    bytes: Vec<u8>,
    calls: Vec<CallBinding>,
}

pub(super) fn capture_text(
    object: &[u8],
    names: &BTreeMap<String, bool>,
    targets: &BTreeSet<String>,
) -> Result<Vec<TextBinding>, String> {
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(object)
        .map_err(|e| e.to_string())?;
    let mut result = Vec::new();
    for (name, &global) in names {
        let mut symbols = elf.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let f = symbols.next().ok_or("missing captured prefix symbol")?;
        if symbols.next().is_some()
            || !f.is_definition()
            || f.is_global() != global
            || f.kind() != SymbolKind::Text
            || f.size() == 0
        {
            return Err("invalid captured prefix symbol identity".into());
        }
        let section = elf
            .section_by_index(f.section_index().ok_or("prefix function missing section")?)
            .map_err(|e| e.to_string())?;
        if section.kind() != SectionKind::Text {
            return Err("prefix function not in text".into());
        }
        let bytes = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("prefix function outside object section")?
            .to_vec();
        let base = f
            .address()
            .checked_sub(section.address())
            .ok_or("prefix object symbol offset")?;
        let end = base
            .checked_add(f.size())
            .ok_or("prefix object function extent")?;
        let mut calls = Vec::new();
        for (offset, reloc) in section
            .relocations()
            .filter(|(offset, _)| *offset >= base && *offset < end)
        {
            let at = usize::try_from(offset - base).map_err(|_| "prefix relocation offset")?;
            // Direct non-PIC x86 call: E8 followed by exactly four bytes.
            // Anything else is outside this initial private fixture.
            if at == 0
                || bytes.get(at - 1) != Some(&0xe8)
                || at.checked_add(4).is_none_or(|last| last > bytes.len())
                || reloc.size() != 32
                || reloc.addend() != -4
                || !matches!(
                    reloc.kind(),
                    RelocationKind::Relative | RelocationKind::PltRelative
                )
            {
                return Err("unsupported prefix text relocation".into());
            }
            let RelocationTarget::Symbol(symbol) = reloc.target() else {
                return Err("prefix relocation target is not a symbol".into());
            };
            let target = elf
                .symbol_by_index(symbol)
                .map_err(|e| e.to_string())?
                .name()
                .map_err(|e| e.to_string())?
                .to_owned();
            if !targets.contains(&target) {
                return Err("prefix relocation outside exact call set".into());
            }
            calls.push(CallBinding { offset: at, target });
        }
        calls.sort_by_key(|call| call.offset);
        if calls.windows(2).any(|p| p[0].offset + 4 > p[1].offset) {
            return Err("overlapping prefix call displacements".into());
        }
        result.push(TextBinding {
            name: name.clone(),
            global,
            bytes,
            calls,
        });
    }
    Ok(result)
}

pub(super) fn bind_text(image: &[u8], bindings: &[TextBinding]) -> Result<(), String> {
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|e| e.to_string())?;
    if elf.kind() != ObjectKind::Executable
        || elf.architecture() != Architecture::X86_64
        || !elf.is_64()
        || !elf.is_little_endian()
        || elf.dynamic_symbols().next().is_some()
    {
        return Err("prefix image must be static x86-64 ELF64".into());
    }
    let symbol = |name: &str| {
        let mut symbols = elf.symbols().filter(|s| s.name() == Ok(name));
        let f = symbols.next().ok_or("missing linked prefix function")?;
        if symbols.next().is_some()
            || !f.is_definition()
            || f.kind() != SymbolKind::Text
            || f.address() == 0
            || f.size() == 0
        {
            return Err("invalid linked prefix function identity");
        }
        Ok(f)
    };
    for binding in bindings {
        let f = symbol(&binding.name)?;
        if f.is_global() != binding.global {
            return Err("linked prefix symbol linkage differs".into());
        }
        let section = elf
            .section_by_index(f.section_index().ok_or("linked prefix section missing")?)
            .map_err(|e| e.to_string())?;
        if section.kind() != SectionKind::Text {
            return Err("linked prefix function outside text".into());
        }
        let actual = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("linked prefix function outside section")?;
        if actual.len() != binding.bytes.len() {
            return Err("linked prefix function extent differs".into());
        }
        let mut expected = binding.bytes.clone();
        for call in &binding.calls {
            let end = call.offset + 4;
            let displacement = i32::from_le_bytes(
                actual
                    .get(call.offset..end)
                    .ok_or("linked prefix call outside text")?
                    .try_into()
                    .map_err(|_| "linked prefix displacement extent")?,
            );
            let return_ip = f
                .address()
                .checked_add(end as u64)
                .ok_or("linked prefix return address overflow")?;
            let actual_target = return_ip
                .checked_add_signed(i64::from(displacement))
                .ok_or("linked prefix call target overflow")?;
            if symbol(&call.target)?.address() != actual_target {
                return Err("linked prefix call target differs".into());
            }
            expected[call.offset..end].copy_from_slice(&actual[call.offset..end]);
        }
        if actual != expected {
            return Err("linked prefix text differs from compiler output".into());
        }
    }
    Ok(())
}

#[cfg(test)]
struct PreparedFixture<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    device: u64,
    inode: u64,
}

pub(super) fn read_image(path: &Path) -> Result<Vec<u8>, String> {
    use std::io::Read;
    if !fs::symlink_metadata(path)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("prefix candidate is not a regular image".into());
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > MAX_IMAGE {
        return Err("prefix candidate image outside budget".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_IMAGE + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() || bytes.len() as u64 > MAX_IMAGE {
        return Err("prefix candidate image extent differs".into());
    }
    Ok(bytes)
}
// Shared exact object/text binding only. This returns bytes, not any
// execution marker, and cannot change or convert a PreparedFixture.
fn link_fixture(proof: &VerifiedFilePrefixComposite, output: &Path) -> Result<Vec<u8>, String> {
    let plan = check(proof)?;
    let (caller, mut captures) = caller_object(plan)?;
    let (helper, helper_captures) = helper_object(proof)?;
    captures.extend(helper_captures);
    let runtime = buffer_link::compile_buffer_runtime_config(false, false, true, true)?;
    link_file_prefix_parts(&caller, &runtime, &helper, output)?;
    let bytes = read_image(output)?;
    bind_text(&bytes, &captures)?;
    Ok(bytes)
}

#[cfg(test)]
fn prepare_fixture(proof: &VerifiedFilePrefixComposite) -> Result<PreparedFixture<'_>, String> {
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = directory.path().join("model-only-file-prefix");
    let bytes = link_fixture(proof, &output)?;
    let path = fs::canonicalize(&output).map_err(|e| e.to_string())?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
    let fixture = PreparedFixture {
        proof,
        bytes,
        directory,
        path,
        device: meta.dev(),
        inode: meta.ino(),
    };
    fixture.check_bytes()?;
    Ok(fixture)
}
#[cfg(test)]
impl PreparedFixture<'_> {
    fn check_bytes(&self) -> Result<(), String> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.permissions().mode() & 0o7777 != 0o400
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_image(&self.path)? != self.bytes
        {
            return Err("private model-only prefix image changed or escaped its directory".into());
        }
        Ok(())
    }
    fn observe(
        &self,
        policy: FilePrefixCompositePolicy<'_>,
    ) -> Result<ElfFilePrefixCompositeObservation, String> {
        let plan = check(self.proof)?;
        let k = if plan.limit == 0 { 2 } else { 3 };
        if policy.max_bytes != plan.limit || policy.allocations.len() > k {
            return Err("prefix model policy outside exact sealed bounds".into());
        }
        self.check_bytes()?;
        let observed = model_closed_file_prefix_composite_elf(&self.bytes, FUEL, policy);
        self.check_bytes()?;
        observed
    }
}

#[cfg(any(test, feature = "own-o0-prefix-model"))]
#[path = "file_prefix_own_model.rs"]
mod own_model;
#[cfg(feature = "own-o0-prefix-model")]
pub use own_model::{
    OwnO0FilePrefixLinkedArtifact, OwnO0FilePrefixModelReport,
    compile_experimental_own_file_prefix_linked, verify_experimental_own_file_prefix_model,
};

#[path = "file_prefix_composite_compare.rs"]
mod compare;

#[cfg(test)]
#[path = "file_prefix_composite_fixture_cases.rs"]
mod cases;

#[path = "file_prefix_composite_build.rs"]
mod build;
#[path = "file_prefix_composite_corpus.rs"]
mod corpus;
pub use build::{FilePrefixArtifactReport, build_file_prefix_elf};

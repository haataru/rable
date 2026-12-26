//! Private test-only lowering of the verified canonical fixed-path file
//! validator. The ordinary acyclic one-byte file route is unchanged. Only
//! controlled scratch-file regression; no executable admission or caller path.
use super::*;
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, RelocationTarget, read::elf::ElfFile64,
};
use rable_logic::VerifiedFileValidator;
use rable_mir::file_validator::{self, FileValidatorOp, FileValidatorPlan, MAX_VALIDATOR_BYTES};
use rable_semantics::{
    ElfFileValidatorObservation, FileValidatorPolicy, model_closed_file_validator_elf,
};

const PATH: &[u8] = b"input.txt";
const FUEL: u64 = 5_000_000;
const MAX_IMAGE: u64 = 16 * 1024 * 1024;
const IMPORTS: [usize; 10] = [
    NEW, PUSH, LEN, CAP, RELEASE, UTF8, FILE_OPEN, FILE_READ, FILE_CLOSE, PATH_VALID,
];

fn check(proof: &VerifiedFileValidator) -> Result<&FileValidatorPlan, String> {
    let plan = proof.plan();
    // The sealed proof is already bound to the exact typed graph. Recheck
    // all stored operations and edges, including infeasible branches.
    file_validator::check(plan).map_err(|why| format!("invalid checked file graph: {why:?}"))?;
    if plan.path != PATH
        || plan.limit > MAX_VALIDATOR_BYTES
        || proof.max_read_requests() != plan.limit + 1
    {
        return Err("unsupported fixed private file-validator profile".into());
    }
    Ok(plan)
}

fn integer(lower: &mut Lower<'_, '_>, value: u64) -> Value {
    lower.b.ins().iconst(I64, value as i64)
}

fn require_equal(lower: &mut Lower<'_, '_>, a: Value, b: Value) {
    let equal = lower.b.ins().icmp(IntCC::Equal, a, b);
    lower.require(equal);
}

// All three reservations in this canonical graph start from the explicit
// empty owner. No resize/reallocation operation is introduced here. Zero
// capacity keeps the existing source-level empty sentinel, and the only
// ordinary negative result for these bounded positive allocations is -7.
fn reserve_exact(
    lower: &mut Lower<'_, '_>,
    owner: usize,
    capacity: Operand,
    success: usize,
) -> Result<(), String> {
    let Operand::U64(capacity) = capacity else {
        return Err("nonliteral reservation in exact file-validator graph".into());
    };
    if capacity > MAX_VALIDATOR_BYTES {
        return Err("file validator reservation outside bound".into());
    }
    let old = lower.get(owner);
    let empty = lower.eq(old, 0);
    lower.require(empty);
    if capacity == 0 {
        lower.constant(success, 1);
    } else {
        let cap = integer(lower, capacity);
        let token = lower.call(NEW, &[cap]);
        let ok = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
        let denied = lower.eq(token, -7);
        let ordinary = lower.b.ins().bor(ok, denied);
        lower.require(ordinary);
        lower.either(
            ok,
            |s| {
                s.put(owner, token);
                let zero = integer(s, 0);
                exact_buffer(s, owner, capacity, zero);
                s.constant(success, 1);
            },
            |s| s.constant(success, 0),
        );
    }
    Ok(())
}

// Check the actual runtime's exact initialized extent and capacity against
// the typed role. A zero-capacity source owner has no native storage token.
fn exact_buffer(lower: &mut Lower<'_, '_>, owner: usize, capacity: u64, length: Value) {
    let token = lower.get(owner);
    if capacity == 0 {
        let empty = lower.eq(token, 0);
        lower.require(empty);
        let no_bytes = lower.eq(length, 0);
        lower.require(no_bytes);
    } else {
        let live = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
        lower.require(live);
        let cap = lower.call(CAP, &[token]);
        let expected = integer(lower, capacity);
        require_equal(lower, cap, expected);
        let len = lower.call(LEN, &[token]);
        require_equal(lower, len, length);
    }
}

fn live_file(lower: &mut Lower<'_, '_>, token: Value) {
    let tagged = lower.b.ins().icmp_imm(IntCC::SignedLessThan, token, 0);
    let serial = lower.b.ins().icmp_imm(IntCC::NotEqual, token, i64::MIN);
    let live = lower.b.ins().band(tagged, serial);
    lower.require(live);
}

// The old FileReadInto lowering intentionally admits a unit request only.
// The new bounded loop has its own exact read rule. Runtime read_into
// already appends the transferred positive count to the initialized prefix;
// no synthetic push, raw pointer, extra read or implicit growth is needed.
fn read_checked(
    lower: &mut Lower<'_, '_>,
    plan: &FileValidatorPlan,
    block: usize,
    op: &Op,
) -> Result<(), String> {
    let Op::FileReadInto {
        file,
        owner,
        requested,
        actual,
        status,
    } = *op
    else {
        return Err("not a file-validator read operation".into());
    };
    let ids = &plan.ids;
    let main = block == plan.cutpoint.read;
    if file != ids.file
        || actual != ids.actual
        || (main
            && (owner != ids.main
                || requested != Operand::Local(ids.requested)
                || status != ids.status))
        || (!main
            && (block != plan.cutpoint.probe
                || owner != ids.probe
                || requested != Operand::U64(1)
                || status != ids.probe_status))
    {
        return Err("file-validator read role binding differs".into());
    }

    let total = lower.get(ids.total);
    let limit = integer(lower, plan.limit);
    let total_ok = lower
        .b
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, total, limit);
    lower.require(total_ok);
    let file = lower.get(file);
    live_file(lower, file);
    let zero = integer(lower, 0);
    let main_token = lower.get(ids.main);
    let probe_token = lower.get(ids.probe);
    let distinct = lower.b.ins().icmp(IntCC::NotEqual, main_token, probe_token);
    lower.require(distinct);
    exact_buffer(lower, ids.main, plan.limit, total);
    exact_buffer(lower, ids.probe, 1, zero);

    let req = lower.value(requested);
    let positive = lower.b.ins().icmp_imm(IntCC::UnsignedGreaterThan, req, 0);
    lower.require(positive);
    let (cap, before) = if main {
        let below = lower.b.ins().icmp(IntCC::UnsignedLessThan, total, limit);
        lower.require(below);
        let remaining = lower.b.ins().isub(limit, total);
        require_equal(lower, req, remaining);
        (plan.limit, total)
    } else {
        require_equal(lower, total, limit);
        let one = integer(lower, 1);
        require_equal(lower, req, one);
        (1, zero)
    };

    let token = lower.get(owner);
    let result = lower.call(FILE_READ, &[file, token, req]);
    let positive = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, result, 0);
    let within = lower
        .b
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, result, req);
    let data = lower.b.ins().band(positive, within);
    let eof = lower.eq(result, 0);
    let error = lower.eq(result, -10);
    let ordinary_terminal = lower.b.ins().bor(eof, error);
    let known = lower.b.ins().bor(data, ordinary_terminal);
    // Stale/bad token, invalid buffer, full, unknown status, or a count
    // beyond the exact request are not ordinary EOF or host read errors.
    lower.require(known);
    let n = lower.b.ins().select(data, result, zero);
    let eof_status = integer(lower, 1);
    let error_status = integer(lower, 2);
    let other_status = lower.b.ins().select(eof, eof_status, error_status);
    let status_value = lower.b.ins().select(data, zero, other_status);

    let next = lower.b.ins().iadd(before, n);
    let no_wrap = lower
        .b
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, next, before);
    lower.require(no_wrap);
    let in_cap = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, next, cap as i64);
    lower.require(in_cap);
    exact_buffer(lower, owner, cap, next);
    if main {
        exact_buffer(lower, ids.probe, 1, zero);
    } else {
        exact_buffer(lower, ids.main, plan.limit, total);
    }
    lower.put(actual, n);
    lower.put(status, status_value);
    Ok(())
}

fn open_checked(
    lower: &mut Lower<'_, '_>,
    plan: &FileValidatorPlan,
    path: usize,
    file: usize,
    error: usize,
    ok_block: ir::Block,
    err_block: ir::Block,
) -> Result<(), String> {
    if path != plan.ids.path || file != plan.ids.file || error != plan.ids.error {
        return Err("file-validator open role binding differs".into());
    }
    let len = integer(lower, PATH.len() as u64);
    exact_buffer(lower, path, PATH.len() as u64, len);
    let token = lower.get(path);
    let result = lower.call(FILE_OPEN, &[token]);
    // The fixed existing runtime uses an opaque high-bit file handle,
    // with nonzero serial. Ordinary failures are host error or bad path;
    // slot exhaustion/protocol errors must not become ordinary denial.
    let tagged = lower.b.ins().icmp_imm(IntCC::SignedLessThan, result, 0);
    let serial = lower.b.ins().icmp_imm(IntCC::NotEqual, result, i64::MIN);
    let success = lower.b.ins().band(tagged, serial);
    let host = lower.eq(result, 1);
    let bad_path = lower.eq(result, 3);
    let denied = lower.b.ins().bor(host, bad_path);
    let known = lower.b.ins().bor(success, denied);
    lower.require(known);
    let opened = lower.b.create_block();
    let failed = lower.b.create_block();
    lower.b.ins().brif(success, opened, &[], failed, &[]);
    lower.b.switch_to_block(opened);
    lower.put(file, result);
    lower.b.ins().jump(ok_block, &[]);
    lower.b.switch_to_block(failed);
    lower.put(error, result);
    lower.b.ins().jump(err_block, &[]);
    Ok(())
}

fn object(proof: &VerifiedFileValidator) -> Result<Vec<u8>, String> {
    let plan = check(proof)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-file-validator", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut functions = [None; FUNCTION_COUNT];
    for i in IMPORTS {
        let (name, nargs) = runtime_function(i);
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(I64); nargs];
        signature.returns.push(ir::AbiParam::new(I64));
        functions[i] = Some(
            module
                .declare_function(name, Linkage::Import, &signature)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut context = module.make_context();
    context.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    context.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &context.func.signature)
        .map_err(|e| e.to_string())?;

    let mut builder_context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut builder_context);
    let blocks: Vec<_> = plan.blocks.iter().map(|_| b.create_block()).collect();
    for id in 0..plan.locals.len() {
        b.declare_var(Variable::from_u32(id as u32), I64);
    }
    let mut lower = Lower {
        b,
        module: &mut module,
        functions,
    };
    // Emit the authenticated graph itself, once per block. The one
    // recurrent edge is from the actual checked positive-count block to
    // its original loop header; seal SSA only after all edges exist.
    for (id, block) in plan.blocks.iter().enumerate() {
        lower.b.switch_to_block(blocks[id]);
        for op in &block.ops {
            match op {
                FileValidatorOp::Base(
                    op @ (Op::Empty { .. }
                    | Op::Assign { .. }
                    | Op::Eq { .. }
                    | Op::Push { .. }
                    | Op::PathValid { .. }
                    | Op::Utf8Valid { .. }
                    | Op::Drop { .. }),
                ) => lower.op(op)?,
                FileValidatorOp::Base(Op::ReserveTo {
                    owner,
                    capacity,
                    success,
                }) => reserve_exact(&mut lower, *owner, *capacity, *success)?,
                FileValidatorOp::Base(op @ Op::FileReadInto { .. }) => {
                    read_checked(&mut lower, plan, id, op)?;
                }
                FileValidatorOp::Base(op @ Op::FileClose { file, .. }) => {
                    let token = lower.get(*file);
                    live_file(&mut lower, token);
                    lower.op(op)?;
                }
                FileValidatorOp::Base(_) => {
                    return Err(
                        "unsupported base operation in private file-validator fixture".into(),
                    );
                }
                FileValidatorOp::LtU64 { dest, left, right } => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let cmp = lower.b.ins().icmp(IntCC::UnsignedLessThan, lhs, rhs);
                    lower.put_bool(*dest, cmp);
                }
                FileValidatorOp::CheckedSubU64 { dest, left, right } => {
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
                FileValidatorOp::CheckedAddU64 { dest, left, right } => {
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
            }
        }
        match block.exit {
            Exit::Goto(next) => {
                lower.b.ins().jump(blocks[next], &[]);
            }
            Exit::Branch {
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
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => open_checked(
                &mut lower,
                plan,
                path,
                file,
                error,
                blocks[ok_block],
                blocks[err_block],
            )?,
            Exit::TryIntoText { .. } => {
                return Err("unexpected text owner exit in checked file-validator graph".into());
            }
            Exit::Return(value) => {
                let Some(value) = value else {
                    return Err("file validator return must carry the status byte".into());
                };
                let result = lower.value(value);
                let canonical = lower
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedLessThanOrEqual, result, 7);
                lower.require(canonical);
                lower.b.ins().return_(&[result]);
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    context.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    let frame = context
        .compiled_code()
        .ok_or("missing private file machine code")?
        .frame_size;
    if frame > 256 * 1024 {
        return Err("private file-validator frame exceeds budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let names = IMPORTS.into_iter().map(|i| runtime_function(i).0).collect();
    buffer_link::validate_object(&bytes, &names, &["rable_main"].into())?;
    // At most the two authenticated sites (main and one-byte probe).
    // For N=0, optimization may remove the unreachable main read.
    let count = read_sites(&bytes)?;
    if (plan.limit == 0 && !(1..=2).contains(&count)) || (plan.limit != 0 && count != 2) {
        return Err("private file-validator machine read-site count differs".into());
    }
    Ok(bytes)
}

fn read_sites(bytes: &[u8]) -> Result<usize, String> {
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|e| e.to_string())?;
    Ok(elf
        .sections()
        .map(|section| {
            section
                .relocations()
                .filter(|(_, relocation)| {
                    let RelocationTarget::Symbol(symbol) = relocation.target() else {
                        return false;
                    };
                    elf.symbol_by_index(symbol)
                        .is_ok_and(|s| s.name().is_ok_and(|name| name == "rable_file_read_into"))
                })
                .count()
        })
        .sum())
}

// Retain the original linked image inside its private directory. Only the
// closed test gate may observe or execute it; there is no publication path.
struct PreparedFixture<'p> {
    proof: &'p VerifiedFileValidator,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}

fn read_fixture_image(output: &Path) -> Result<Vec<u8>, String> {
    use std::io::Read;
    if !fs::symlink_metadata(output)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("private file-validator candidate is not a regular image".into());
    }
    let file = fs::File::open(output).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > MAX_IMAGE {
        return Err("private file-validator image exceeds budget".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_IMAGE + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() || bytes.len() as u64 > MAX_IMAGE {
        return Err("private file-validator image length differs".into());
    }
    Ok(bytes)
}

fn prepare_fixture(proof: &VerifiedFileValidator) -> Result<PreparedFixture<'_>, String> {
    let caller = object(proof)?;
    let runtime = buffer_link::compile_buffer_runtime_config(true, false, true, true)?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = directory.path().join("private-file-validator");
    link_parts(&caller, Some(&runtime), None, &output)?;
    let bytes = read_fixture_image(&output)?;
    let path = fs::canonicalize(&output).map_err(|e| e.to_string())?;
    let fixture = PreparedFixture {
        proof,
        bytes,
        directory,
        path,
    };
    fixture.check_bytes()?;
    Ok(fixture)
}

impl PreparedFixture<'_> {
    fn check_bytes(&self) -> Result<(), String> {
        if fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_fixture_image(&self.path)? != self.bytes
        {
            return Err(
                "private file validator candidate changed or escaped its temporary directory"
                    .into(),
            );
        }
        Ok(())
    }

    fn observe(
        &self,
        policy: FileValidatorPolicy<'_>,
    ) -> Result<ElfFileValidatorObservation, String> {
        let plan = check(self.proof)?;
        if policy.max_bytes != plan.limit {
            return Err("file model limit differs from the exact sealed plan".into());
        }
        self.check_bytes()?;
        let observation = model_closed_file_validator_elf(&self.bytes, FUEL, policy);
        self.check_bytes()?;
        observation
    }
}

#[path = "file_validator_fixture_cases.rs"]
mod cases;

#[test]
fn private_file_validator_rejects_other_path_and_mutated_graph() {
    let other = FileValidatorPlan::canonical(b"other.txt", 4096).unwrap();
    let proof = rable_logic::verify_file_validator(&other).unwrap();
    assert!(check(&proof).is_err());
    let mut changed = FileValidatorPlan::canonical(PATH, 4096).unwrap();
    changed.blocks[changed.cutpoint.back_edge].exit = Exit::Goto(changed.cutpoint.probe);
    assert!(rable_logic::verify_file_validator(&changed).is_err());
}

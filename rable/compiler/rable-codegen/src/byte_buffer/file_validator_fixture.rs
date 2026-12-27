//! Private test-only lowering of the verified canonical fixed-path file
//! validator. The ordinary acyclic one-byte file route is unchanged. Only
//! controlled scratch-file regression; no executable admission or caller path.
use super::file_acquisition_lower::{
    AcquisitionLayout, PATH, live_file, open_checked, read_checked, reserve_exact,
};
use super::*;
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, RelocationTarget, read::elf::ElfFile64,
};
use rable_logic::VerifiedFileValidator;
use rable_mir::file_validator::{self, FileValidatorOp, FileValidatorPlan, MAX_VALIDATOR_BYTES};
use rable_semantics::{
    ElfFileValidatorObservation, FileValidatorPolicy, model_closed_file_validator_elf,
};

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

fn object(proof: &VerifiedFileValidator) -> Result<Vec<u8>, String> {
    let plan = check(proof)?;
    let layout = AcquisitionLayout::validator(plan);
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
                    read_checked(&mut lower, &layout, id, op)?;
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
                &layout,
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

//! Native backend for the separately verified bounded bulk stream plan.
//! No acyclic/scalar token is accepted by this module's admission path.
use super::*;
use rable_mir::bulk_stream_loop::{self, BulkStreamOp, BulkStreamPlan, MAX_BULK_BYTES};
use rable_mir::stream_loop::StreamOp;

// The helper owns and publishes the initialized suffix. A positive actual
// count must not be followed by a second push or an allocation.
fn read_bulk(
    lower: &mut Lower<'_, '_>,
    owner: usize,
    requested: Operand,
    actual: usize,
    status: usize,
) {
    let token = lower.get(owner);
    let req = lower.value(requested);
    let live = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
    lower.require(live);
    let positive = lower.b.ins().icmp_imm(IntCC::UnsignedGreaterThan, req, 0);
    let bounded =
        lower
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThanOrEqual, req, MAX_BULK_BYTES as i64);
    let valid_request = lower.b.ins().band(positive, bounded);
    lower.require(valid_request);

    let result = lower.call(READ_BULK_STDIN, &[token, req]);
    let positive_count = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, result, 0);
    let within_request = lower
        .b
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, result, req);
    let data = lower.b.ins().band(positive_count, within_request);
    let eof = lower.eq(result, 0);
    let error = lower.eq(result, -10);
    let nondata = lower.b.ins().bor(eof, error);
    let known = lower.b.ins().bor(data, nondata);
    // Token/range/protocol errors, unknown negative statuses and counts
    // above the request are not ordinary source-level EOF or failure.
    lower.require(known);

    let zero = lower.b.ins().iconst(I64, 0);
    let eof_status = lower.b.ins().iconst(I64, 1);
    let error_status = lower.b.ins().iconst(I64, 2);
    let n = lower.b.ins().select(data, result, zero);
    let nondata_status = lower.b.ins().select(eof, eof_status, error_status);
    let s = lower.b.ins().select(data, zero, nondata_status);
    lower.put(actual, n);
    lower.put(status, s);
}

fn bulk_object(plan: &BulkStreamPlan) -> Result<Vec<u8>, String> {
    bulk_stream_loop::check(plan)
        .map_err(|e| format!("invalid verified bulk stream loop: {e:?}"))?;

    // No push, scalar I/O, UTF-8 or append import is admitted by this fixed
    // profile. The opt-in stream object additionally exports the bounded
    // write helper but the caller does not import it.
    let imports = BTreeSet::from([NEW, GROW, LEN, CAP, RELEASE, READ_BULK_STDIN]);
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-bulk-stream-loop", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut functions = [None; FUNCTION_COUNT];
    for &i in &imports {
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

    // Each canonical block is emitted once. The existing header block is
    // the latch's jump target; SSA sealing waits for that backward edge.
    for (id, block) in plan.blocks.iter().enumerate() {
        lower.b.switch_to_block(blocks[id]);
        for op in &block.ops {
            match op {
                BulkStreamOp::Base(StreamOp::Buffer(
                    op @ (Op::Empty { .. }
                    | Op::ReserveTo { .. }
                    | Op::Assign { .. }
                    | Op::Eq { .. }
                    | Op::Len { .. }
                    | Op::Drop { .. }),
                )) => {
                    lower.op(op)?;
                    if id == plan.cutpoint.exit
                        && let Op::Len { dest, .. } = op
                    {
                        // Cross-check the runtime's initialized count before
                        // consuming its owner and returning the full result.
                        let length = lower.get(*dest);
                        let total = lower.get(plan.ids.total);
                        let matched = lower.b.ins().icmp(IntCC::Equal, length, total);
                        lower.require(matched);
                    }
                }
                BulkStreamOp::Base(StreamOp::LtU64 { dest, left, right }) => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let cmp = lower.b.ins().icmp(IntCC::UnsignedLessThan, lhs, rhs);
                    lower.put_bool(*dest, cmp);
                }
                BulkStreamOp::Base(_) => {
                    return Err("unsupported base operation in bulk-stream-loop backend".into());
                }
                BulkStreamOp::CheckedSubU64 { dest, left, right } => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let valid = lower
                        .b
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, lhs, rhs);
                    lower.require(valid);
                    let difference = lower.b.ins().isub(lhs, rhs);
                    lower.put(*dest, difference);
                }
                BulkStreamOp::CheckedAddU64 { dest, left, right } => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let sum = lower.b.ins().iadd(lhs, rhs);
                    let not_wrapped =
                        lower
                            .b
                            .ins()
                            .icmp(IntCC::UnsignedGreaterThanOrEqual, sum, lhs);
                    lower.require(not_wrapped);
                    lower.put(*dest, sum);
                }
                BulkStreamOp::ReadBulkStdin {
                    owner,
                    requested,
                    actual,
                    status,
                } => {
                    read_bulk(&mut lower, *owner, *requested, *actual, *status);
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
                lower
                    .b
                    .ins()
                    .brif(condition, blocks[then_block], &[], blocks[else_block], &[]);
            }
            Exit::TryIntoText { .. } | Exit::TryOpenReadonly { .. } => {
                return Err("owning Result outside checked stream-loop profile".into());
            }
            Exit::Return(value) => {
                let Some(value) = value else {
                    return Err("bulk-stream-loop return must be an unsigned word".into());
                };
                let result = lower.value(value);
                let within_bound = lower.b.ins().icmp_imm(
                    IntCC::UnsignedLessThanOrEqual,
                    result,
                    plan.limit as i64,
                );
                lower.require(within_bound);
                lower.b.ins().return_(&[result]);
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();

    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    let frame = context
        .compiled_code()
        .ok_or("missing bulk-stream-loop machine code")?
        .frame_size;
    if frame > 256 * 1024 {
        return Err("bulk-stream-loop frame exceeds native budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let names = imports.into_iter().map(|i| runtime_function(i).0).collect();
    buffer_link::validate_object(&bytes, &names, &["rable_main"].into())?;
    Ok(bytes)
}

pub(super) fn emit(
    verified: &rable_logic::VerifiedBulkStreamLoop,
    output: &Path,
) -> Result<(), String> {
    let caller = bulk_object(verified.plan())?;
    let runtime = buffer_link::compile_stream_runtime()?;
    link_parts(&caller, Some(&runtime), None, output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_object::object::{
        Object, ObjectSection, ObjectSymbol, RelocationTarget, read::elf::ElfFile64,
    };

    fn read_calls(bytes: &[u8]) -> usize {
        let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes).unwrap();
        elf.sections()
            .map(|section| {
                section
                    .relocations()
                    .filter(|(_, relocation)| {
                        let RelocationTarget::Symbol(symbol) = relocation.target() else {
                            return false;
                        };
                        elf.symbol_by_index(symbol).is_ok_and(|symbol| {
                            symbol
                                .name()
                                .is_ok_and(|name| name == "rable_buffer_read_stdin")
                        })
                    })
                    .count()
            })
            .sum()
    }

    #[test]
    fn one_bulk_read_site_at_both_bounds_and_no_unroll() {
        let one = rable_logic::verify_bounded_bulk_stream(&BulkStreamPlan::canonical(1).unwrap())
            .unwrap();
        let max = rable_logic::verify_bounded_bulk_stream(
            &BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap(),
        )
        .unwrap();
        let small = bulk_object(one.plan()).unwrap();
        let large = bulk_object(max.plan()).unwrap();
        assert_eq!(read_calls(&small), 1);
        assert_eq!(read_calls(&large), 1);
        assert!(large.len() < small.len() * 2);
    }

    #[test]
    fn native_return_register_retains_full_bulk_count() {
        use std::{fs::File, process::Stdio};
        let verified = rable_logic::verify_bounded_bulk_stream(
            &BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap(),
        )
        .unwrap();
        let caller = bulk_object(verified.plan()).unwrap();
        let runtime = buffer_link::compile_stream_runtime().unwrap();
        let work = tempfile::tempdir().unwrap();
        fs::write(work.path().join("main.o"), caller).unwrap();
        fs::write(work.path().join("runtime.o"), runtime).unwrap();
        // Test-only startup reports the native full return register, not
        // a source write effect and not the normal process exit-byte ABI.
        fs::write(
            work.path().join("start.s"),
            r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_main
    sub $16,%rsp
    mov %rax,(%rsp)
    mov $1,%eax
    mov $1,%edi
    mov %rsp,%rsi
    mov $8,%edx
    syscall
    xor %edi,%edi
    cmp $8,%rax
    je 1f
    mov $1,%edi
1:
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#,
        )
        .unwrap();
        run(Command::new("as")
            .current_dir(work.path())
            .args(["--64", "-o", "start.o", "start.s"]))
        .unwrap();
        run(Command::new("ld").current_dir(work.path()).args([
            "-m",
            "elf_x86_64",
            "-static",
            "-z",
            "noexecstack",
            "--build-id=none",
            "-e",
            "_start",
            "-o",
            "full",
            "start.o",
            "main.o",
            "runtime.o",
        ]))
        .unwrap();
        let input = work.path().join("input");
        fs::write(&input, vec![255; MAX_BULK_BYTES as usize + 8]).unwrap();
        let observed = Command::new(work.path().join("full"))
            .stdin(Stdio::from(File::open(input).unwrap()))
            .output()
            .unwrap();
        assert!(observed.status.success());
        assert_eq!(observed.stdout, MAX_BULK_BYTES.to_le_bytes());
    }
    #[test]
    fn altered_backedge_and_count_updates_are_not_native_admitted() {
        let mut changed = BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap();
        changed.blocks[changed.cutpoint.latch].exit = Exit::Goto(changed.cutpoint.body);
        assert!(bulk_object(&changed).is_err());
        assert!(rable_logic::verify_bounded_bulk_stream(&changed).is_err());
        let mut changed = BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap();
        let BulkStreamOp::CheckedAddU64 { right, .. } = &mut changed.blocks[4].ops[0] else {
            panic!("expected canonical count update");
        };
        *right = Operand::Local(changed.ids.requested);
        assert!(bulk_object(&changed).is_err());
        assert!(rable_logic::verify_bounded_bulk_stream(&changed).is_err());
    }
}

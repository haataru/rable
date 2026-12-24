//! Native lowering of the separately admitted canonical bounded stream loop.
//! The existing acyclic backend and its proof token are unchanged.
use super::*;
use rable_mir::stream_loop::{self, StreamLoopPlan, StreamOp};

fn stream_object(plan: &StreamLoopPlan) -> Result<Vec<u8>, String> {
    stream_loop::check(plan).map_err(|e| format!("invalid verified stream loop: {e:?}"))?;

    // This profile deliberately uses only the existing scalar byte I/O and
    // owned-buffer runtime. Any change to its canonical operations must pass
    // a separate backend review, even if a future IR checker accepts it.
    let imports = BTreeSet::from([NEW, GROW, PUSH, LEN, CAP, RELEASE, READ_STDIN]);
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-stream-loop", default_libcall_names())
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

    // Emit each typed block exactly once. In particular the canonical latch
    // jumps back to the existing header block; no literal expansion of N.
    // Cranelift SSA variables remain unsealed until all predecessors
    // (including the latch) have been emitted.
    for (id, block) in plan.blocks.iter().enumerate() {
        lower.b.switch_to_block(blocks[id]);
        for op in &block.ops {
            match op {
                StreamOp::Buffer(
                    op @ (Op::Empty { .. }
                    | Op::ReserveTo { .. }
                    | Op::Assign { .. }
                    | Op::ReadStdinByte { .. }
                    | Op::Eq { .. }
                    | Op::Push { .. }
                    | Op::Len { .. }
                    | Op::Drop { .. }),
                ) => {
                    lower.op(op)?;
                    if let Op::Push { success, .. } = op {
                        // The header invariant plus successful reservation
                        // proves every push is possible. Keep a defensive
                        // trap: an unexpected runtime violation may not take
                        // the proof-infeasible ordinary return-0 handler.
                        let pushed = lower.get(*success);
                        lower.require(pushed);
                    }
                }
                StreamOp::Buffer(_) => {
                    return Err("unsupported buffer operation in stream-loop backend".into());
                }
                StreamOp::LtU64 { dest, left, right } => {
                    let lhs = lower.value(*left);
                    let rhs = lower.value(*right);
                    let cmp = lower.b.ins().icmp(IntCC::UnsignedLessThan, lhs, rhs);
                    lower.put_bool(*dest, cmp);
                }
                StreamOp::CheckedIncU64 { dest, value } => {
                    let before = lower.value(*value);
                    // The loop proof bounds the counter by 64; independently
                    // retain the checked arithmetic semantics in native code.
                    let valid = lower.b.ins().icmp_imm(IntCC::NotEqual, before, -1);
                    lower.require(valid);
                    let after = lower.b.ins().iadd_imm(before, 1);
                    lower.put(*dest, after);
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
                    return Err("stream-loop return must be an unsigned word".into());
                };
                let result = lower.value(value);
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
        .ok_or("missing stream-loop machine code")?
        .frame_size;
    if frame > 256 * 1024 {
        return Err("stream-loop frame exceeds native budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let names = imports.into_iter().map(|i| runtime_function(i).0).collect();
    buffer_link::validate_object(&bytes, &names, &["rable_main"].into())?;
    Ok(bytes)
}

pub(super) fn emit(
    verified: &rable_logic::VerifiedStreamLoop,
    output: &Path,
) -> Result<(), String> {
    let caller = stream_object(verified.plan())?;
    let runtime = buffer_link::compile_buffer_runtime(false, false)?;
    let io = io_link::compile_runtime()?;
    link_parts(&caller, Some(&runtime), Some(&io), output)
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
            .map(|sect| {
                sect.relocations()
                    .filter(|(_, relocation)| {
                        let RelocationTarget::Symbol(symbol) = relocation.target() else {
                            return false;
                        };
                        elf.symbol_by_index(symbol).is_ok_and(|symbol| {
                            symbol.name().is_ok_and(|name| name == "rable_io_read_byte")
                        })
                    })
                    .count()
            })
            .sum()
    }

    #[test]
    fn loop_has_one_static_read_call_site_and_no_literal_expansion() {
        let one =
            rable_logic::verify_bounded_stream(&StreamLoopPlan::canonical(1).unwrap()).unwrap();
        let max =
            rable_logic::verify_bounded_stream(&StreamLoopPlan::canonical(64).unwrap()).unwrap();
        let small = stream_object(one.plan()).unwrap();
        let large = stream_object(max.plan()).unwrap();
        assert_eq!(read_calls(&small), 1);
        assert_eq!(read_calls(&large), 1);
        assert!(large.len() < small.len() * 2);
    }

    #[test]
    fn altered_graph_is_rejected_by_backend_and_never_admitted() {
        let mut plan = StreamLoopPlan::canonical(64).unwrap();
        plan.blocks[plan.cutpoint.latch].exit = Exit::Goto(plan.cutpoint.body);
        assert!(stream_object(&plan).is_err());
        assert!(rable_logic::verify_bounded_stream(&plan).is_err());
    }
}

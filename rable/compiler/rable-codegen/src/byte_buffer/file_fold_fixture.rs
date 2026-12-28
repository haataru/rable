//! Native caller lowering for a sealed bounded file fold.
//! The sampled checked build gate is separate; no runtime-file read or
//! application process can be triggered by object generation.
use super::file_acquisition_lower::{AcquisitionLayout, exact_buffer, open_checked, validator_op};
use super::file_prefix_composite_fixture::{bind_text, capture_text, read_image};
use super::*;
use cranelift_module::FuncId;
use rable_logic::file_fold::{FileFoldScratch, PrivateFileFoldAbi, VerifiedFileFold};
use rable_mir::file_validator::{self, FileValidatorOp, FileValidatorPlan};
use std::os::unix::fs::PermissionsExt;

#[path = "file_fold_build.rs"]
mod build;
#[path = "file_fold_object.rs"]
mod object;
pub use build::{FileFoldArtifactReport, build_file_fold_elf};
#[path = "file_fold_report_build.rs"]
mod report_build;
pub use report_build::{FileFoldReportArtifact, build_file_report_elf};

#[derive(Clone, Copy)]
struct Calls {
    init: ir::FuncRef,
    step: ir::FuncRef,
    finish: ir::FuncRef,
}

fn direct(lower: &mut Lower<'_, '_>, f: ir::FuncRef, args: &[Value]) -> Value {
    let inst = lower.b.ins().call(f, args);
    lower.b.inst_results(inst)[0]
}

// This is reached between Drop(probe) and Drop(main) at the canonical
// cleanup cutpoint. Ordinary close errors consume the file too, but copy
// nothing. Invalid UTF-8 is ordinary binary input: classifiers 0 and 1
// are both successes here, not two different application operations.
fn snapshot(lower: &mut Lower<'_, '_>, plan: &FileValidatorPlan, slot: ir::StackSlot) {
    let i = &plan.ids;
    let closed = lower.get(i.closed);
    let primary = lower.get(i.primary);
    let success = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, primary, 1);
    let closed_ok = lower.eq(closed, 1);
    let ready = lower.b.ins().band(success, closed_ok);
    let start = lower.b.create_block();
    let done = lower.b.create_block();
    lower.b.ins().brif(ready, start, &[], done, &[]);
    lower.b.switch_to_block(start);
    for id in [i.path, i.file, i.probe] {
        let v = lower.get(id);
        let empty = lower.eq(v, 0);
        lower.require(empty);
    }
    let complete = lower.get(i.complete);
    let eof = lower.eq(complete, 1);
    lower.require(eof);
    let total = lower.get(i.total);
    let within = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, total, plan.limit as i64);
    lower.require(within);
    exact_buffer(lower, i.main, plan.limit, total);
    if plan.limit == 0 {
        lower.b.ins().jump(done, &[]);
    } else {
        let token = lower.get(i.main);
        let head = lower.b.create_block();
        let body = lower.b.create_block();
        lower.b.append_block_param(head, I64);
        let zero = lower.b.ins().iconst(I64, 0);
        lower.b.ins().jump(head, &[zero]);
        lower.b.switch_to_block(head);
        let pos = lower.b.block_params(head)[0];
        let active = lower.b.ins().icmp(IntCC::UnsignedLessThan, pos, total);
        lower.b.ins().brif(active, body, &[], done, &[]);
        lower.b.switch_to_block(body);
        let v = lower.call(READ, &[token, pos]);
        let valid = lower
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThanOrEqual, v, 255);
        lower.require(valid);
        let octet = lower.b.ins().ireduce(ir::types::I8, v);
        let base = lower.b.ins().stack_addr(I64, slot, 0);
        let address = lower.b.ins().iadd(base, pos);
        lower.b.ins().store(ir::MemFlags::new(), octet, address, 0);
        let next = lower.b.ins().iadd_imm(pos, 1);
        lower.b.ins().jump(head, &[next]);
    }
    lower.b.switch_to_block(done);
}

fn committed(lower: &mut Lower<'_, '_>, slot: ir::StackSlot, s: FileFoldScratch) -> Vec<Value> {
    (0..s.state_words)
        .map(|w| {
            lower
                .b
                .ins()
                .stack_load(I64, slot, s.committed_offset as i32 + (8 * w) as i32)
        })
        .collect()
}

// Pack an exact, positive chunk from the initialized snapshot. The final
// short chunk performs no load of padding; unused lanes remain zero.
fn pack(lower: &mut Lower<'_, '_>, base: Value, pos: Value, used: Value) -> (Value, Value) {
    let head = lower.b.create_block();
    let body = lower.b.create_block();
    let end = lower.b.create_block();
    for _ in 0..3 {
        lower.b.append_block_param(head, I64);
    }
    let zero = lower.b.ins().iconst(I64, 0);
    lower.b.ins().jump(head, &[zero, zero, zero]);
    lower.b.switch_to_block(head);
    let j = lower.b.block_params(head)[0];
    let lo = lower.b.block_params(head)[1];
    let hi = lower.b.block_params(head)[2];
    let active = lower.b.ins().icmp(IntCC::UnsignedLessThan, j, used);
    lower.b.ins().brif(active, body, &[], end, &[]);
    lower.b.switch_to_block(body);
    let ix = lower.b.ins().iadd(pos, j);
    let addr = lower.b.ins().iadd(base, ix);
    let byte = lower.b.ins().uload8(I64, ir::MemFlags::new(), addr, 0);
    let lane = lower.b.ins().band_imm(j, 7);
    let shift = lower.b.ins().ishl_imm(lane, 3);
    let value = lower.b.ins().ishl(byte, shift);
    let low = lower.b.ins().icmp_imm(IntCC::UnsignedLessThan, j, 8);
    let a = lower.b.ins().bor(lo, value);
    let b = lower.b.ins().bor(hi, value);
    let a = lower.b.ins().select(low, a, lo);
    let b = lower.b.ins().select(low, hi, b);
    let next = lower.b.ins().iadd_imm(j, 1);
    lower.b.ins().jump(head, &[next, a, b]);
    lower.b.switch_to_block(end);
    (lo, hi)
}

fn fold(
    lower: &mut Lower<'_, '_>,
    plan: &FileValidatorPlan,
    slot: ir::StackSlot,
    s: FileFoldScratch,
    calls: Calls,
) -> Value {
    let i = &plan.ids;
    for id in [i.path, i.file, i.probe, i.main] {
        let v = lower.get(id);
        let empty = lower.eq(v, 0);
        lower.require(empty);
    }
    for id in [i.complete, i.closed] {
        let flag = lower.get(id);
        let yes = lower.eq(flag, 1);
        lower.require(yes);
    }
    let total = lower.get(i.total);
    let within = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, total, plan.limit as i64);
    lower.require(within);
    let ptr = lower
        .b
        .ins()
        .stack_addr(I64, slot, s.committed_offset as i32);
    let sentinel = direct(lower, calls.init, &[ptr]);
    let ok = lower.eq(sentinel, 0);
    lower.require(ok);
    if plan.limit > 0 {
        let head = lower.b.create_block();
        let body = lower.b.create_block();
        let done = lower.b.create_block();
        lower.b.append_block_param(head, I64);
        let zero = lower.b.ins().iconst(I64, 0);
        lower.b.ins().jump(head, &[zero]);
        lower.b.switch_to_block(head);
        let offset = lower.b.block_params(head)[0];
        let active = lower.b.ins().icmp(IntCC::UnsignedLessThan, offset, total);
        lower.b.ins().brif(active, body, &[], done, &[]);
        lower.b.switch_to_block(body);
        let rem = lower.b.ins().isub(total, offset);
        let max = lower.b.ins().iconst(I64, 16);
        let short = lower.b.ins().icmp(IntCC::UnsignedLessThan, rem, max);
        let used = lower.b.ins().select(short, rem, max);
        let base = lower.b.ins().stack_addr(I64, slot, 0);
        let (lo, hi) = pack(lower, base, offset, used);
        let ptr = lower
            .b
            .ins()
            .stack_addr(I64, slot, s.proposal_offset as i32);
        let mut args = vec![ptr];
        args.extend(committed(lower, slot, s));
        args.extend([lo, hi, used]);
        let sentinel = direct(lower, calls.step, &args);
        let ok = lower.eq(sentinel, 0);
        lower.require(ok);
        for w in 0..s.state_words {
            let at = (8 * w) as i32;
            let v = lower
                .b
                .ins()
                .stack_load(I64, slot, s.proposal_offset as i32 + at);
            lower
                .b
                .ins()
                .stack_store(v, slot, s.committed_offset as i32 + at);
        }
        let next = lower.b.ins().iadd(offset, used);
        lower.b.ins().jump(head, &[next]);
        lower.b.switch_to_block(done);
    }
    let args = committed(lower, slot, s);
    let v = direct(lower, calls.finish, &args);
    let ok = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, v, 127);
    lower.require(ok);
    v
}

#[test]
fn bounded_file_fold_private_linked_machine_geometry_without_execution() {
    // Includes a tiny nonuniform final chunk, allocation-free main snapshot
    // and maximum prefix. No file opened or application binary started.
    use rable_logic::file_fold::verify_file_fold;
    use rable_mir::pure_file_fold::lower_standalone;
    let source = r#"
struct State {count:u64, nonempty:bool}
#[verified] #[total]
fn fold_init()->State {return new State {count:0,nonempty:false};}
#[verified] #[total]
fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096}
    requires{used>=1 && used<=16}
{
    let mut count:u64=s.count+used;
    if count>4096 {count=4096;}
    return new State{count:count,nonempty:true};
}
#[verified] #[total]
fn fold_finish(s:State)->u8
    ensures{result<=127}
{
    if s.nonempty {return 1;} return 0;
}
"#;
    let pure = lower_standalone(&rable_syntax::parse(source).unwrap()).unwrap();
    for limit in [0, 17, 4096] {
        let plan = FileValidatorPlan::canonical(file_acquisition_lower::PATH, limit).unwrap();
        let proof = verify_file_fold(&pure, &plan).unwrap();
        let (image, frame) = object::image(&proof).unwrap();
        assert!(image.starts_with(b"\x7fELF"));
        let shape = proof.private_abi().unwrap().scratch();
        assert!(frame.slot_offset + shape.slot_bytes <= frame.frame_size);
        assert!(frame.slot_offset.is_multiple_of(8));
        use rable_semantics::StreamFixtureScalar;
        assert_eq!(
            frame.state_types,
            [StreamFixtureScalar::U64, StreamFixtureScalar::Bool]
        );
        assert_eq!(frame.step_site.is_some(), limit > 0);
        assert_eq!(frame.read_site.is_some(), limit > 0);
        let sites = [
            Some(frame.init_site),
            frame.step_site,
            Some(frame.finish_site),
            frame.read_site,
        ];
        let distinct: BTreeSet<_> = sites.into_iter().flatten().collect();
        assert_eq!(distinct.len(), if limit == 0 { 2 } else { 4 });
    }
}

#[cfg(test)]
#[path = "file_fold_model_cases.rs"]
mod model_cases;

#[path = "file_fold_report_compare.rs"]
mod report_compare;

#[cfg(test)]
#[path = "file_fold_report_machine_cases.rs"]
mod report_machine_cases;

#[cfg(test)]
pub(crate) use build::compare_fold_trace as compare_own_fold_trace;
#[cfg(test)]
pub(crate) use report_compare::compare_report as compare_own_fold_report;

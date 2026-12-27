//! Shared private machine lowering of the two independently proof-bound
//! fixed-path acquisition skeletons. These role descriptors are only
//! lowering metadata, never a validator or prefix proof token.
use super::*;
use rable_mir::{file_prefix::FilePrefixPlan, file_validator::MAX_VALIDATOR_BYTES};

#[cfg(test)]
use rable_mir::file_validator::FileValidatorPlan;

pub(super) const PATH: &[u8] = b"input.txt";

pub(super) struct AcquisitionLayout {
    path: usize,
    file: usize,
    error: usize,
    main: usize,
    probe: usize,
    actual: usize,
    requested: usize,
    status: usize,
    probe_status: usize,
    total: usize,
    limit: u64,
    read_block: usize,
    probe_block: usize,
}

impl AcquisitionLayout {
    // Callers separately recheck their exact sealed graph before obtaining
    // these ordinary local identities. No source, proof or role is coerced
    // from one profile into the other.
    #[cfg(test)]
    pub(super) fn validator(plan: &FileValidatorPlan) -> Self {
        let i = &plan.ids;
        Self {
            path: i.path,
            file: i.file,
            error: i.error,
            main: i.main,
            probe: i.probe,
            actual: i.actual,
            requested: i.requested,
            status: i.status,
            probe_status: i.probe_status,
            total: i.total,
            limit: plan.limit,
            read_block: plan.cutpoint.read,
            probe_block: plan.cutpoint.probe,
        }
    }

    pub(super) fn prefix(plan: &FilePrefixPlan) -> Self {
        let i = &plan.ids;
        Self {
            path: i.path,
            file: i.file,
            error: i.error,
            main: i.main,
            probe: i.probe,
            actual: i.actual,
            requested: i.requested,
            status: i.status,
            probe_status: i.probe_status,
            total: i.total,
            limit: plan.limit,
            read_block: plan.cutpoints.acquisition.read,
            probe_block: plan.cutpoints.acquisition.probe,
        }
    }
}
pub(super) fn integer(lower: &mut Lower<'_, '_>, value: u64) -> Value {
    lower.b.ins().iconst(I64, value as i64)
}

pub(super) fn require_equal(lower: &mut Lower<'_, '_>, a: Value, b: Value) {
    let equal = lower.b.ins().icmp(IntCC::Equal, a, b);
    lower.require(equal);
}

// All three reservations in this canonical graph start from the explicit
// empty owner. No resize/reallocation operation is introduced here. Zero
// capacity keeps the existing source-level empty sentinel, and the only
// ordinary negative result for these bounded positive allocations is -7.
pub(super) fn reserve_exact(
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
pub(super) fn exact_buffer(lower: &mut Lower<'_, '_>, owner: usize, capacity: u64, length: Value) {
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

pub(super) fn live_file(lower: &mut Lower<'_, '_>, token: Value) {
    let tagged = lower.b.ins().icmp_imm(IntCC::SignedLessThan, token, 0);
    let serial = lower.b.ins().icmp_imm(IntCC::NotEqual, token, i64::MIN);
    let live = lower.b.ins().band(tagged, serial);
    lower.require(live);
}

// The old FileReadInto lowering intentionally admits a unit request only.
// The new bounded loop has its own exact read rule. Runtime read_into
// already appends the transferred positive count to the initialized prefix;
// no synthetic push, raw pointer, extra read or implicit growth is needed.
pub(super) fn read_checked(
    lower: &mut Lower<'_, '_>,
    layout: &AcquisitionLayout,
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
    let ids = layout;
    let main = block == layout.read_block;
    if file != ids.file
        || actual != ids.actual
        || (main
            && (owner != ids.main
                || requested != Operand::Local(ids.requested)
                || status != ids.status))
        || (!main
            && (block != layout.probe_block
                || owner != ids.probe
                || requested != Operand::U64(1)
                || status != ids.probe_status))
    {
        return Err("file-validator read role binding differs".into());
    }

    let total = lower.get(ids.total);
    let limit = integer(lower, layout.limit);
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
    exact_buffer(lower, ids.main, layout.limit, total);
    exact_buffer(lower, ids.probe, 1, zero);

    let req = lower.value(requested);
    let positive = lower.b.ins().icmp_imm(IntCC::UnsignedGreaterThan, req, 0);
    lower.require(positive);
    let (cap, before) = if main {
        let below = lower.b.ins().icmp(IntCC::UnsignedLessThan, total, limit);
        lower.require(below);
        let remaining = lower.b.ins().isub(limit, total);
        require_equal(lower, req, remaining);
        (layout.limit, total)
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
        exact_buffer(lower, ids.main, layout.limit, total);
    }
    lower.put(actual, n);
    lower.put(status, status_value);
    Ok(())
}

pub(super) fn open_checked(
    lower: &mut Lower<'_, '_>,
    layout: &AcquisitionLayout,
    path: usize,
    file: usize,
    error: usize,
    ok_block: ir::Block,
    err_block: ir::Block,
) -> Result<(), String> {
    if path != layout.path || file != layout.file || error != layout.error {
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

// Shared only by the two private fixtures after exact validator proof rebinding.
// This routine never accepts a caller-selected file operation or runtime index.
#[cfg(test)]
pub(super) fn validator_op(
    lower: &mut Lower<'_, '_>,
    layout: &AcquisitionLayout,
    id: usize,
    op: &rable_mir::file_validator::FileValidatorOp,
) -> Result<(), String> {
    use rable_mir::file_validator::FileValidatorOp;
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
        }) => reserve_exact(lower, *owner, *capacity, *success)?,
        FileValidatorOp::Base(op @ Op::FileReadInto { .. }) => {
            read_checked(lower, layout, id, op)?;
        }
        FileValidatorOp::Base(op @ Op::FileClose { file, .. }) => {
            let token = lower.get(*file);
            live_file(lower, token);
            lower.op(op)?;
        }
        FileValidatorOp::Base(_) => {
            return Err("unsupported base operation in private file-validator fixture".into());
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
    Ok(())
}

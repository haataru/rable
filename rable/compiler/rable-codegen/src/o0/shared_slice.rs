//! First original dynamic shared slice over a full nonempty owned array.
//! Exact captured range and two-word ABI; no exclusive, partial/child view,
//! forwarding, arbitrary index/pointer, general source graph or host route.
//! A separate opt-in admits only strict nonempty partial views.
use super::{
    asm::{
        AscendingArray, Assembler, Condition, FrameLayout, FunctionId, Register, link_functions,
    },
    fixed_shared_array::{Region, literal, scalar_stage, source_value, wire},
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{
    BinOp, CheckKind, Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty,
};
use rable_semantics::{
    FixedSharedArrayOp, Outcome, SharedSliceLeaf, SharedSliceObservation, SharedSliceOp,
    SharedSlicePlan, SharedSliceRead, Value, compare_model_return, execute,
    model_closed_o0_partial_shared_slice_elf, model_closed_o0_shared_slice_elf,
};
use std::collections::{BTreeMap, BTreeSet};
const FUEL: u64 = 100_000;
const CAP: usize = rable_mir::MAX_SHARED_SLICE_LEN;
fn err(s: &str) -> String {
    format!("private full-owner shared slice O0: {s}")
}
fn ae(e: super::asm::AsmError) -> String {
    err(&e.to_string())
}
fn u(n: u64) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(n as i128),
    }
}
fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}
fn literal_true(e: &Expr) -> bool {
    e.ty == Ty::Bool && e.kind == ExprKind::Bool(true)
}
fn word(t: &Ty) -> Result<(), String> {
    WordKind::from_ty(t)
        .map(|_| ())
        .map_err(|why| err(&format!("{why:?}")))
}
fn ref_base(f: &Function, formal: usize, base: &Expr, elem: &Ty) -> bool {
    base.ty == Ty::Slice(Box::new(elem.clone()))
        && matches!(&base.kind,ExprKind::Deref(r) if r.kind==ExprKind::Local(formal)&&r.ty==f.locals[formal].ty)
}
fn leaf(proof: &VerifiedProgram, f: &Function) -> Result<(usize, SharedSliceLeaf), String> {
    let [formal] = f.params.as_slice() else {
        return Err(err("exact single shared slice formal"));
    };
    if !f.total
        || f.blocks.len() != 1
        || f.entry != 0
        || f.locals.len() > 256
        || f.blocks[0].statements.len() > 4096
        || proof.block_unreachable(&f.name, 0)
    {
        return Err(err("leaf straight original source"));
    }
    let decl = f
        .locals
        .get(*formal)
        .ok_or_else(|| err("slice formal absent"))?;
    let (elem, exclusive) = decl
        .ty
        .borrowed_slice()
        .ok_or_else(|| err("exact dynamic slice type"))?;
    if exclusive
        || decl.mutable
        || f.locals
            .iter()
            .enumerate()
            .any(|(i, l)| i != *formal && l.ty != f.ret)
    {
        return Err(err("shared formal or scalar leaf aliases differ"));
    }
    word(&f.ret)?;
    let access =
        |e: &Expr, previous: Option<(CheckKind, &Expr)>| -> Result<SharedSliceLeaf, String> {
            match &e.kind {
                ExprKind::Len(base)
                    if e.ty == Ty::U64
                        && ref_base(f, *formal, base, elem)
                        && f.ret == Ty::U64
                        && f.requires.iter().all(literal_true) =>
                {
                    Ok(SharedSliceLeaf::Length)
                }
                ExprKind::Index(base, index)
                    if e.ty == *elem
                        && f.ret == *elem
                        && index.ty == Ty::U64
                        && ref_base(f, *formal, base, elem) =>
                {
                    let ExprKind::Int(n) = index.kind else {
                        return Err(err("first slice leaf requires constant relative index"));
                    };
                    let i = usize::try_from(n)
                        .ok()
                        .filter(|&i| i < CAP)
                        .ok_or_else(|| err("relative index cap"))?;
                    let bound = bin(
                        BinOp::Lt,
                        (**index).clone(),
                        Expr {
                            ty: Ty::U64,
                            kind: ExprKind::Len(base.clone()),
                        },
                    );
                    if previous != Some((CheckKind::Bounds, &bound))
                        || f.requires
                            .iter()
                            .filter(|e| !literal_true(e))
                            .ne(std::iter::once(&bound))
                    {
                        return Err(err("exact source relative bound and precondition required"));
                    }
                    Ok(SharedSliceLeaf::Index(i))
                }
                _ => Err(err(
                    "first leaf must return original view length or constant relative cell",
                )),
            }
        };
    let mut previous = None;
    let mut selected = None;
    let mut init = BTreeSet::new();
    let mut checks = BTreeSet::new();
    for stmt in &f.blocks[0].statements {
        match stmt {
            Statement::Check {
                id,
                kind,
                predicate,
                ..
            } if checks.insert(*id) && proof.check_proved(&f.name, *id) => {
                previous = Some((*kind, predicate))
            }
            Statement::Assign {
                place: Place::Local(id),
                value,
            } if *id != *formal
                && f.locals
                    .get(*id)
                    .is_some_and(|l| l.ty == value.ty && l.ty == f.ret) =>
            {
                match value.kind {
                    ExprKind::Local(from) if init.contains(&from) => {}
                    _ if selected.is_none() => selected = Some(access(value, previous)?),
                    _ => return Err(err("only one original leaf observation")),
                }
                init.insert(*id);
                previous = None;
            }
            _ => return Err(err("unsupported stored slice leaf operation")),
        }
    }
    let Terminator::Return(e) = &f.blocks[0].terminator else {
        return Err(err("slice leaf return absent"));
    };
    let selected = match e.kind {
        ExprKind::Local(id) if init.contains(&id) && e.ty == f.ret => {
            selected.ok_or_else(|| err("original slice leaf observation absent"))?
        }
        _ if selected.is_none() => access(e, previous)?,
        _ => return Err(err("slice leaf return does not bind source observation")),
    };
    Ok((*formal, selected))
}
#[derive(Debug)]
struct Range<'p> {
    start: &'p Expr,
    end: &'p Expr,
    bound: &'p Expr,
}
#[derive(Debug)]
struct Plan<'p> {
    partial: bool,
    proof: &'p VerifiedProgram,
    root: usize,
    helper: usize,
    formal: usize,
    leaf: SharedSliceLeaf,
    frame: FrameLayout,
    ops: Vec<SharedSliceOp>,
    result: usize,
}
fn ordinary_op(op: FixedSharedArrayOp) -> Result<SharedSliceOp, String> {
    Ok(match op {
        FixedSharedArrayOp::Immediate { slot, word } => SharedSliceOp::Immediate { slot, word },
        FixedSharedArrayOp::Move { from, to } => SharedSliceOp::Move { from, to },
        _ => return Err(err("fixed borrow cannot become slice transport")),
    })
}
fn immutable_u64(f: &Function, e: &Expr) -> Result<usize, String> {
    let ExprKind::Local(id) = e.kind else {
        return Err(err("exact captured range local"));
    };
    if e.ty != Ty::U64
        || f.locals
            .get(id)
            .is_none_or(|l| l.ty != Ty::U64 || l.mutable)
    {
        return Err(err("capture must be original immutable u64"));
    }
    Ok(id)
}
fn plan(proof: &VerifiedProgram, partial: bool) -> Result<Plan<'_>, String> {
    let p = proof.program();
    if p.functions.len() != 2 {
        return Err(err("two original functions required"));
    }
    crate::shared_ref::validate(p)?;
    let root = p
        .functions
        .iter()
        .position(|f| f.name == "main")
        .ok_or_else(|| err("original main absent"))?;
    let helper = 1 - root;
    let f = &p.functions[root];
    let g = &p.functions[helper];
    let (formal, leaf) = leaf(proof, g)?;
    if !f.verified
        || !f.total
        || !f.params.is_empty()
        || f.requires.iter().any(|e| !literal_true(e))
        || f.blocks.len() != 1
        || f.entry != 0
        || f.locals.len() > 256
        || f.blocks[0].statements.len() > 4096
        || proof.block_unreachable(&f.name, 0)
        || g.name == "main"
    {
        return Err(err("closed straight original root"));
    }
    word(&f.ret)?;
    let formal_ty = &g.locals[formal].ty;
    let (elem, _) = formal_ty
        .borrowed_slice()
        .ok_or_else(|| err("original slice formal"))?;
    let mut regions = vec![];
    let mut total = 0usize;
    let mut stage = 0usize;
    for l in &f.locals {
        let (n, array) = if let Ty::Array(t, n) = &l.ty {
            word(t)?;
            if !(1..=256).contains(n) {
                return Err(err("nonempty backing bound"));
            }
            stage = stage.max(*n);
            (*n, true)
        } else {
            word(&l.ty)?;
            (1, false)
        };
        regions.push(Region {
            first: total,
            len: n,
            array,
        });
        total = total
            .checked_add(n)
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("root local bank"))?;
    }
    let frame = FrameLayout::new(
        total
            .checked_add(stage)
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("root stage bank"))?,
    )
    .map_err(ae)?;
    let mut ops = vec![];
    let mut init = BTreeSet::new();
    let mut known = vec![None; f.locals.len()];
    let mut ranges = BTreeMap::new();
    let mut checks = BTreeSet::new();
    let mut previous = vec![];
    let mut calls = 0usize;
    for (statement, s) in f.blocks[0].statements.iter().enumerate() {
        match s {
            Statement::Check {
                id,
                kind,
                predicate,
                ..
            } if checks.insert(*id) && proof.check_proved(&f.name, *id) => {
                previous.push((*kind, predicate));
                continue;
            }
            Statement::Assign {
                place: Place::Local(id),
                value,
            } => {
                let l = f
                    .locals
                    .get(*id)
                    .ok_or_else(|| err("original destination absent"))?;
                if l.ty != value.ty {
                    return Err(err("source destination type"));
                }
                let r = regions[*id];
                if r.array {
                    match &value.kind {
                        ExprKind::Array(xs) => {
                            let Ty::Array(t, n) = &l.ty else {
                                unreachable!()
                            };
                            if xs.len() != *n || xs.iter().any(|x| &x.ty != t.as_ref()) {
                                return Err(err("exact backing initializer"));
                            }
                            for (i, x) in xs.iter().enumerate() {
                                ops.push(ordinary_op(scalar_stage(
                                    x,
                                    f,
                                    &regions,
                                    &init,
                                    total + i,
                                )?)?);
                            }
                        }
                        ExprKind::Local(src)
                            if f.locals.get(*src).is_some_and(|l| l.ty == value.ty)
                                && init.contains(src) =>
                        {
                            for i in 0..r.len {
                                ops.push(SharedSliceOp::Move {
                                    from: regions[*src].slot(i)?,
                                    to: total + i,
                                });
                            }
                        }
                        _ => return Err(err("unsupported original backing value")),
                    }
                    for i in 0..r.len {
                        ops.push(SharedSliceOp::Move {
                            from: total + i,
                            to: r.slot(i)?,
                        });
                    }
                    known[*id] = None;
                } else if let ExprKind::Binary(BinOp::Sub, hi, lo) = &value.kind {
                    let hi_id = immutable_u64(f, hi)?;
                    let lo_id = immutable_u64(f, lo)?;
                    if value.ty != Ty::U64
                        || l.mutable
                        || !init.contains(&hi_id)
                        || !init.contains(&lo_id)
                    {
                        return Err(err("range length immutable original subtraction"));
                    }
                    let [(CheckKind::Bounds, bound), (CheckKind::Overflow, overflow)] =
                        previous.as_slice()
                    else {
                        return Err(err(
                            "range length requires exact adjacent original Bounds and Overflow",
                        ));
                    };
                    let fits = Expr {
                        ty: Ty::Bool,
                        kind: ExprKind::Fits {
                            ty: Ty::U64,
                            value: Box::new(value.clone()),
                        },
                    };
                    if **overflow != fits {
                        return Err(err("exact captured range overflow proof"));
                    }
                    let hi_word = known[hi_id].ok_or_else(|| {
                        err("first range endpoints must be closed original values")
                    })?;
                    let lo_word =
                        known[lo_id].ok_or_else(|| err("first range lower endpoint absent"))?;
                    known[*id] = Some(
                        u64::checked_sub(hi_word, lo_word)
                            .ok_or_else(|| err("range length source underflow"))?,
                    );
                    if ranges
                        .insert(
                            *id,
                            Range {
                                start: lo,
                                end: hi,
                                bound,
                            },
                        )
                        .is_some()
                    {
                        return Err(err("duplicate captured source length"));
                    }
                    ops.push(SharedSliceOp::RangeLength {
                        hi: regions[hi_id].slot(0)?,
                        lo: regions[lo_id].slot(0)?,
                        to: r.slot(0)?,
                    });
                } else {
                    ops.push(ordinary_op(scalar_stage(
                        value,
                        f,
                        &regions,
                        &init,
                        r.slot(0)?,
                    )?)?);
                    known[*id] = match value.kind {
                        ExprKind::Local(src) => known[src],
                        _ => Some(literal(value)?),
                    };
                }
                init.insert(*id);
            }
            Statement::Call {
                dest,
                function,
                args,
            } if function == &g.name && args.len() == 1 => {
                let a = &args[0];
                let ExprKind::BorrowSlice { local, start, len } = &a.kind else {
                    return Err(err(
                        "direct original slice only; no child or forwarded view",
                    ));
                };
                let start_id = immutable_u64(f, start)?;
                let len_id = immutable_u64(f, len)?;
                let owner = f
                    .locals
                    .get(*local)
                    .ok_or_else(|| err("source owner absent"))?;
                let Ty::Array(ty, n) = &owner.ty else {
                    return Err(err("exact original slice owner type"));
                };
                if a.ty != *formal_ty
                    || ty.as_ref() != elem
                    || !(1..=CAP).contains(n)
                    || !init.contains(local)
                    || f.locals.get(*dest).is_none_or(|l| l.ty != g.ret)
                {
                    return Err(err("exact shared full-owner source call shape"));
                }
                let range = ranges
                    .get(&len_id)
                    .ok_or_else(|| err("original captured range length absent"))?;
                let bound = bin(
                    BinOp::And,
                    bin(BinOp::Le, (**start).clone(), range.end.clone()),
                    bin(BinOp::Le, range.end.clone(), u(*n as u64)),
                );
                let cap = bin(BinOp::Le, (**len).clone(), u(CAP as u64));
                if range.start != start.as_ref()
                    || range.bound != &bound
                    || previous.as_slice() != [(CheckKind::Bounds, &cap)]
                    || !view_matches(partial, known[start_id], known[len_id], *n)
                {
                    return Err(err(if partial {
                        "exact original strict partial nonempty range/length/cap proof"
                    } else {
                        "exact original full-owner range/length/cap proof; no partial windows"
                    }));
                }
                if matches!(leaf,SharedSliceLeaf::Index(i) if known[len_id].is_none_or(|n|i as u64>=n))
                {
                    return Err(err("source relative leaf bound"));
                }
                let r = regions[*local];
                ops.push(SharedSliceOp::Borrow {
                    statement,
                    owner: *local,
                    first: r.first,
                    owner_len: *n,
                    start: regions[start_id].slot(0)?,
                    length: regions[len_id].slot(0)?,
                    dest: regions[*dest].slot(0)?,
                });
                calls += 1;
                init.insert(*dest);
                known[*dest] = None;
            }
            _ => return Err(err("unsupported stored original root operation")),
        }
        previous.clear();
        if ops.len() > 16_384 {
            return Err(err("root operation budget"));
        }
    }
    let Terminator::Return(e) = &f.blocks[0].terminator else {
        return Err(err("root return absent"));
    };
    let ExprKind::Local(result) = e.kind else {
        return Err(err("root exact scalar local return"));
    };
    if e.ty != f.ret
        || f.locals.get(result).is_none_or(|l| l.ty != e.ty)
        || !init.contains(&result)
        || calls == 0
    {
        return Err(err("root return/call source identity"));
    }
    Ok(Plan {
        partial,
        proof,
        root,
        helper,
        formal,
        leaf,
        frame,
        ops,
        result: regions[result].slot(0)?,
    })
}
fn view_matches(partial: bool, start: Option<u64>, len: Option<u64>, owner_len: usize) -> bool {
    let (Some(lo), Some(len)) = (start, len) else {
        return false;
    };
    let n = owner_len as u64;
    if partial {
        len > 0 && len < n && lo.checked_add(len).is_some_and(|end| end <= n)
    } else {
        lo == 0 && len == n
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Emission {
    partial: bool,
    original: Program,
    formal: usize,
    text: Vec<u8>,
    model: SharedSlicePlan,
}
fn emit(p: &Plan<'_>) -> Result<Emission, String> {
    use Register::{Rax, Rcx, Rsi};
    let mut root = Assembler::new();
    root.prologue(p.frame).map_err(ae)?;
    let trap = root.new_label().map_err(ae)?;
    let mut calls = vec![];
    for op in &p.ops {
        match *op {
            SharedSliceOp::Immediate { slot, word } => {
                root.mov_imm(Rax, word).map_err(ae)?;
                root.store(p.frame.slot(slot).map_err(ae)?, Rax)
                    .map_err(ae)?;
            }
            SharedSliceOp::Move { from, to } => {
                root.load(Rax, p.frame.slot(from).map_err(ae)?)
                    .map_err(ae)?;
                root.store(p.frame.slot(to).map_err(ae)?, Rax).map_err(ae)?;
            }
            SharedSliceOp::RangeLength { hi, lo, to } => {
                root.load(Rax, p.frame.slot(hi).map_err(ae)?).map_err(ae)?;
                root.load(Rcx, p.frame.slot(lo).map_err(ae)?).map_err(ae)?;
                root.sub(Rax, Rcx).map_err(ae)?;
                root.jcc(Condition::Below, trap).map_err(ae)?;
                root.store(p.frame.slot(to).map_err(ae)?, Rax).map_err(ae)?;
            }
            SharedSliceOp::Borrow {
                first,
                owner_len,
                start,
                length,
                dest,
                ..
            } => {
                root.load(Rax, p.frame.slot(start).map_err(ae)?)
                    .map_err(ae)?;
                if p.partial {
                    // Start < owner extent; remaining capacity is computed
                    // without overflow. Capture a positive length strictly
                    // smaller than the owner and at most that remainder.
                    root.mov_imm(Rcx, owner_len as u64).map_err(ae)?;
                    root.cmp(Rax, Rcx).map_err(ae)?;
                    root.jcc(Condition::AboveEq, trap).map_err(ae)?;
                    root.sub(Rcx, Rax).map_err(ae)?;
                    root.load(Rax, p.frame.slot(length).map_err(ae)?)
                        .map_err(ae)?;
                    root.test(Rax, Rax).map_err(ae)?;
                    root.jcc(Condition::Eq, trap).map_err(ae)?;
                    root.cmp(Rax, Rcx).map_err(ae)?;
                    root.jcc(Condition::Above, trap).map_err(ae)?;
                    root.mov_imm(Rcx, owner_len as u64).map_err(ae)?;
                    root.cmp(Rax, Rcx).map_err(ae)?;
                    root.jcc(Condition::AboveEq, trap).map_err(ae)?;
                    root.mov_reg(Rsi, Rax).map_err(ae)?;
                    root.load(Rax, p.frame.slot(start).map_err(ae)?)
                        .map_err(ae)?;
                    root.partial_shared_array_argument(
                        AscendingArray::new(p.frame, first, owner_len).map_err(ae)?,
                    )
                    .map_err(ae)?;
                } else {
                    root.test(Rax, Rax).map_err(ae)?;
                    root.jcc(Condition::Ne, trap).map_err(ae)?;
                    root.load(Rax, p.frame.slot(length).map_err(ae)?)
                        .map_err(ae)?;
                    root.mov_imm(Rcx, owner_len as u64).map_err(ae)?;
                    root.cmp(Rax, Rcx).map_err(ae)?;
                    root.jcc(Condition::Ne, trap).map_err(ae)?;
                    root.shared_array_argument(
                        AscendingArray::new(p.frame, first, owner_len).map_err(ae)?,
                    )
                    .map_err(ae)?;
                    root.load(Rsi, p.frame.slot(length).map_err(ae)?)
                        .map_err(ae)?;
                }
                calls.push(root.call_local(FunctionId::new(p.helper)).map_err(ae)?);
                root.store(p.frame.slot(dest).map_err(ae)?, Rax)
                    .map_err(ae)?;
            }
        }
    }
    root.load(Rax, p.frame.slot(p.result).map_err(ae)?)
        .map_err(ae)?;
    root.epilogue().map_err(ae)?;
    root.bind(trap).map_err(ae)?;
    root.trap().map_err(ae)?;
    let mut helper = Assembler::new();
    helper
        .prologue(FrameLayout::new(0).map_err(ae)?)
        .map_err(ae)?;
    let trap = helper.new_label().map_err(ae)?;
    helper.mov_reg(Rcx, Rsi).map_err(ae)?;
    helper.mov_imm(Rax, CAP as u64).map_err(ae)?;
    helper.cmp(Rax, Rcx).map_err(ae)?;
    helper.jcc(Condition::Below, trap).map_err(ae)?;
    match p.leaf {
        SharedSliceLeaf::Length => helper.mov_reg(Rax, Rsi).map_err(ae)?,
        SharedSliceLeaf::Index(index) => {
            helper.shared_slice_guarded_cell(index, trap).map_err(ae)?
        }
    };
    helper.epilogue().map_err(ae)?;
    helper.bind(trap).map_err(ae)?;
    helper.trap().map_err(ae)?;
    let (text, ranges, sites) = link_functions(
        vec![
            root.finish_relocatable(FunctionId::new(p.root))
                .map_err(ae)?,
            helper
                .finish_relocatable(FunctionId::new(p.helper))
                .map_err(ae)?,
        ],
        FunctionId::new(p.root),
    )
    .map_err(ae)?
    .into_parts();
    let [a, b] = ranges.as_slice() else {
        return Err(err("source linked function ranges"));
    };
    if a.function != FunctionId::new(p.root)
        || a.start != 0
        || a.end != b.start
        || b.function != FunctionId::new(p.helper)
        || b.end != text.len()
        || sites.len() != calls.len()
        || sites.iter().zip(&calls).any(|(s, c)| {
            s.caller != a.function
                || s.target != b.function
                || s.local_opcode_offset != c.opcode_offset
                || s.local_return_offset != c.return_offset
        })
    {
        return Err(err("exact linked source call sites"));
    }
    Ok(Emission {
        partial: p.partial,
        original: p.proof.program().clone(),
        formal: p.formal,
        text,
        model: SharedSlicePlan {
            frame_words: p.frame.slot_count(),
            original_root: p.root,
            original_helper: p.helper,
            helper_offset: b.start,
            leaf: p.leaf,
            ops: p.ops.clone(),
            result_slot: p.result,
        },
    })
}
#[cfg(test)]
fn candidate(p: &VerifiedProgram) -> Result<(Emission, Vec<u8>), String> {
    candidate_profile(p, false)
}
fn candidate_profile(p: &VerifiedProgram, partial: bool) -> Result<(Emission, Vec<u8>), String> {
    let e = emit(&plan(p, partial)?)?;
    let b = super::image(&super::Text::new(e.text.clone(), 0)?)?;
    Ok((e, b))
}
// Independently derive source extent and returned relative cell from original
// MIR and Value semantics; no machine slots, emitted call plan, or metadata.
fn independent_source(
    proof: &VerifiedProgram,
    partial: bool,
) -> Result<(Outcome, Vec<SharedSliceRead>), String> {
    let p = proof.program();
    let root = p
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("source main"))?;
    let leaf = p
        .functions
        .iter()
        .find(|f| f.name != "main")
        .ok_or_else(|| err("source helper"))?;
    let candidates = leaf.blocks[0]
        .statements
        .iter()
        .filter_map(|s| match s {
            Statement::Assign { value, .. } => Some(value),
            _ => None,
        })
        .chain(match &leaf.blocks[0].terminator {
            Terminator::Return(e) => Some(e),
            _ => None,
        });
    let mut selected = None;
    for e in candidates {
        let k = match &e.kind {
            ExprKind::Len(_) => Some(None),
            ExprKind::Index(_, idx) => {
                let ExprKind::Int(i) = idx.kind else {
                    return Err(err("source relative index"));
                };
                Some(Some(
                    usize::try_from(i).map_err(|_| err("source relative index"))?,
                ))
            }
            _ => None,
        };
        if let Some(k) = k
            && selected.replace(k).is_some()
        {
            return Err(err("source multiple leaf observations"));
        }
    }
    let index = selected.ok_or_else(|| err("source leaf observation absent"))?;
    let mut values = vec![None; root.locals.len()];
    let mut reads = vec![];
    for (statement, s) in root.blocks[0].statements.iter().enumerate() {
        match s {
            Statement::Check { .. } => {}
            Statement::Assign {
                place: Place::Local(id),
                value,
            } => {
                let v = if let ExprKind::Binary(BinOp::Sub, hi, lo) = &value.kind {
                    let (Value::U64(a), Value::U64(b)) =
                        (source_value(hi, &values)?, source_value(lo, &values)?)
                    else {
                        return Err(err("source range value kinds"));
                    };
                    Value::U64(
                        a.checked_sub(b)
                            .ok_or_else(|| err("source range underflow"))?,
                    )
                } else {
                    source_value(value, &values)?
                };
                values[*id] = Some(v);
            }
            Statement::Call {
                dest,
                function,
                args,
            } if function == &leaf.name && args.len() == 1 => {
                let ExprKind::BorrowSlice { local, start, len } = &args[0].kind else {
                    return Err(err("source original direct slice"));
                };
                let (Value::U64(start), Value::U64(length)) =
                    (source_value(start, &values)?, source_value(len, &values)?)
                else {
                    return Err(err("source original slice extent"));
                };
                let Some(Value::Array(cells)) = &values[*local] else {
                    return Err(err("source original slice owner"));
                };
                // Separate from the emitter's admission: the actual original
                // semantic values determine the half-open view. Do not feed
                // the entire owner to the helper for a partial view.
                let lo = usize::try_from(start).map_err(|_| err("source start extent"))?;
                let count = usize::try_from(length).map_err(|_| err("source length extent"))?;
                let hi = lo
                    .checked_add(count)
                    .ok_or_else(|| err("source end overflow"))?;
                let valid = if partial {
                    count > 0 && count < cells.len() && hi <= cells.len()
                } else {
                    lo == 0 && count == cells.len() && count > 0
                };
                if !valid || count > CAP {
                    return Err(err("source exact view extent"));
                }
                let view = cells
                    .get(lo..hi)
                    .ok_or_else(|| err("source captured view outside owner"))?;
                let owner_words = cells.iter().map(wire).collect::<Result<Vec<_>, _>>()?;
                let Outcome::Returned(v) =
                    execute(p, function, &[Value::SharedSlice(view.to_vec())], FUEL)
                else {
                    return Err(err("source original slice helper incomplete"));
                };
                let result = wire(&v)?;
                if index.map_or(Some(length), |i| view.get(i).and_then(|v| wire(v).ok()))
                    != Some(result)
                {
                    return Err(err("source original relative cell/length differs"));
                }
                reads.push(SharedSliceRead {
                    statement,
                    owner: *local,
                    owner_words,
                    start,
                    length,
                    index,
                    result,
                });
                values[*dest] = Some(v);
            }
            _ => return Err(err("source trace unsupported original root")),
        }
    }
    let Terminator::Return(e) = &root.blocks[0].terminator else {
        return Err(err("source root return absent"));
    };
    let outcome = execute(p, "main", &[], FUEL);
    if outcome != Outcome::Returned(source_value(e, &values)?) {
        return Err(err("full source outcome differs"));
    }
    Ok((outcome, reads))
}
fn observe(
    proof: &VerifiedProgram,
    e: &Emission,
    b: &[u8],
) -> Result<SharedSliceObservation, String> {
    if emit(&plan(proof, e.partial)?)? != *e || b.get(193..) != Some(e.text.as_slice()) {
        return Err(err("exact retained source and machine identity differs"));
    }
    let a = if e.partial {
        model_closed_o0_partial_shared_slice_elf(b, FUEL, &e.model)?
    } else {
        model_closed_o0_shared_slice_elf(b, FUEL, &e.model)?
    };
    let (outcome, reads) = independent_source(proof, e.partial)?;
    if a.reads != reads {
        return Err(err(
            "original owner/range/relative result chronology differs",
        ));
    }
    compare_model_return(&outcome, &a.elf)?;
    Ok(a)
}

/// Original source-bound strict partial view data only. No path,
/// publication, native execution or broader ABI authority.
#[cfg(feature = "own-o0-partial-shared-slice-model")]
pub struct OwnO0PartialSharedSliceModel<'p> {
    proof: &'p VerifiedProgram,
    emission: Emission,
    bytes: Box<[u8]>,
    observed: SharedSliceObservation,
}
#[cfg(feature = "own-o0-partial-shared-slice-model")]
impl std::fmt::Debug for OwnO0PartialSharedSliceModel<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0PartialSharedSliceModel")
            .field("byte_len", &self.bytes.len())
            .field("observation", &self.observed)
            .finish_non_exhaustive()
    }
}
#[cfg(feature = "own-o0-partial-shared-slice-model")]
impl OwnO0PartialSharedSliceModel<'_> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn observation(&self) -> &SharedSliceObservation {
        &self.observed
    }
    pub fn check_binding(
        &self,
        proof: &VerifiedProgram,
    ) -> Result<(), super::experimental::OwnO0Error> {
        use super::experimental::OwnO0Error::BindingRejected;
        if !std::ptr::eq(self.proof, proof) || !self.emission.partial {
            return Err(BindingRejected(err(
                "detached original strict partial view",
            )));
        }
        let observed = observe(proof, &self.emission, &self.bytes).map_err(BindingRejected)?;
        if observed != self.observed {
            return Err(BindingRejected(err(
                "strict partial view chronology changed",
            )));
        }
        Ok(())
    }
}
/// Explicit mode; never recategorizes the old full-owner route or falls
/// back to another source graph when a partial view is inadmissible.
#[cfg(feature = "own-o0-partial-shared-slice-model")]
pub fn model_experimental_own_o0_partial_shared_slice(
    proof: &VerifiedProgram,
) -> Result<OwnO0PartialSharedSliceModel<'_>, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let (emission, bytes) = candidate_profile(proof, true).map_err(OwnO0Error::RouteRejected)?;
    let observed = observe(proof, &emission, &bytes).map_err(OwnO0Error::ModelRejected)?;
    let model = OwnO0PartialSharedSliceModel {
        proof,
        emission,
        bytes: bytes.into_boxed_slice(),
        observed,
    };
    model.check_binding(proof)?;
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn proof(src: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    #[test]
    fn full_owner_dynamic_length_same_helper_different_original_extents() {
        let p = proof(
            "#[total] fn measure(s:&[u16])->u64 ensures{result==(*s).len()}{return (*s).len();}
          #[verified] #[total] fn main()->u64 ensures{result==5}{
            let a:[u16;2]=[7,19];let b:[u16;5]=[2,4,6,8,65535];
            let lo:u64=0;let hi:u64=2;let first:u64=measure(&a[lo..hi]);return measure(&b[0..5]);
          }",
        );
        let (e, b) = candidate(&p).unwrap();
        let a = observe(&p, &e, &b).unwrap();
        assert_eq!(a.elf.exit_arg, 5);
        assert_eq!(
            a.reads
                .iter()
                .map(|r| (r.start, r.length, r.index, r.result))
                .collect::<Vec<_>>(),
            [(0, 2, None, 2), (0, 5, None, 5)]
        );
        assert_eq!(a.reads[0].owner_words, [7, 19]);
        assert_eq!(a.reads[1].owner_words, [2, 4, 6, 8, 65535]);
        assert_eq!(candidate(&p).unwrap(), (e, b));
    }
    #[test]
    fn shared_relative_cell_actual_bound_and_original_peer_preservation() {
        let p=proof("#[total] fn read(s:&[i16])->i16 requires{1<(*s).len()} ensures{result==old(*s)[1]}{return (*s)[1];}
          #[verified] #[total] fn main()->i16 ensures{result==-32768}{let a:[i16;2]=[1,73];let b:[i16;3]=[3,-32768,5];let x:i16=read(&a[0..2]);let y:i16=read(&b[0..3]);return read(&b[0..3]);}");
        let (e, b) = candidate(&p).unwrap();
        let a = observe(&p, &e, &b).unwrap();
        let full = (-32768i64) as u64;
        assert_eq!(a.elf.exit_arg, full);
        assert_eq!(
            a.reads
                .iter()
                .map(|r| (r.length, r.index, r.result))
                .collect::<Vec<_>>(),
            [(2, Some(1), 73), (3, Some(1), full), (3, Some(1), full)]
        );
        assert_eq!(a.reads[0].owner_words, [1, 73]);
        assert_eq!(a.reads[1].owner_words, [3, full, 5]);
        let mut wrong = e.model.clone();
        wrong.leaf = SharedSliceLeaf::Index(2);
        assert!(model_closed_o0_shared_slice_elf(&b, FUEL, &wrong).is_err());
        let mut wrong = e.model.clone();
        let call = wrong
            .ops
            .iter_mut()
            .find(|o| matches!(o, SharedSliceOp::Borrow { .. }))
            .unwrap();
        let SharedSliceOp::Borrow { owner_len, .. } = call else {
            unreachable!()
        };
        *owner_len += 1;
        assert!(model_closed_o0_shared_slice_elf(&b, FUEL, &wrong).is_err());
        let mut raw = b.clone();
        let pc = 193
            + e.model.helper_offset
            + e.text[e.model.helper_offset..]
                .windows(2)
                .position(|w| w == [0x0f, 0x83])
                .unwrap();
        raw[pc + 1] = 0x82;
        assert!(model_closed_o0_shared_slice_elf(&raw, FUEL, &e.model).is_err());
        let mut raw = b.clone();
        let pc = 193
            + e.text
                .windows(3)
                .position(|w| w == [0x48, 0x8d, 0xbd])
                .unwrap();
        raw[pc + 3] ^= 8;
        assert!(model_closed_o0_shared_slice_elf(&raw, FUEL, &e.model).is_err());
        let mut detached = e;
        let c = detached
            .model
            .ops
            .iter_mut()
            .find(|op| matches!(op, SharedSliceOp::Borrow { .. }))
            .unwrap();
        let SharedSliceOp::Borrow { owner, .. } = c else {
            unreachable!()
        };
        *owner += 1;
        assert!(observe(&p, &detached, &b).is_err());
    }
    #[test]
    fn original_valid_partial_or_exclusive_views_are_not_first_full_owner_route() {
        let p=proof("#[total] fn measure(s:&[u8])->u64 ensures{result==(*s).len()}{return (*s).len();}
          #[verified] #[total] fn main()->u64 ensures{result==2}{let a:[u8;3]=[2,3,4];return measure(&a[1..3]);}");
        assert!(crate::shared_ref::validate(p.program()).is_ok());
        assert!(candidate(&p).is_err());
        let p=proof("#[total] fn measure(s:&mut [u8])->u64 ensures{result==old(*s).len() && (*s).len()==old(*s).len()}{return (*s).len();}
          #[verified] #[total] fn main()->u64 ensures{result==2}{let mut a:[u8;2]=[2,3];return measure(&mut a[0..2]);}");
        assert!(crate::shared_ref::validate(p.program()).is_ok());
        assert!(candidate(&p).is_err());
    }
}

#[cfg(all(test, feature = "own-o0-partial-shared-slice-model"))]
#[test]
fn original_partial_slice_actual_offset_bytes_guard_and_report_tampering_no_launch() {
    let src="#[total] fn inspect(s:&[u64])->u64 requires{1<(*s).len()} ensures{result==old(*s)[1]}{return (*s)[1];}
        #[verified] #[total] fn main()->u64 ensures{result==301}{let a:[u64;4]=[17,63,301,7];return inspect(&a[1..3]);}";
    let lowered = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let proof = rable_logic::verify(&lowered).verified.unwrap();
    // Existing full-owner route does not silently broaden.
    assert!(candidate(&proof).is_err());
    let mut m = model_experimental_own_o0_partial_shared_slice(&proof).unwrap();
    assert_eq!(m.observation().elf.exit_arg, 301);
    let fresh = m.bytes.to_vec();
    let lea = fresh
        .windows(4)
        .position(|w| w == [0x48, 0x8d, 0x3c, 0xc7])
        .unwrap();
    let mut bad = fresh.clone();
    bad[lea + 3] = 0x87; // RAX*4 instead of canonical source word stride
    assert!(model_closed_o0_partial_shared_slice_elf(&bad, FUEL, &m.emission.model).is_err());
    let mut bad = fresh.clone();
    let load = 193
        + m.emission.model.helper_offset
        + m.emission.text[m.emission.model.helper_offset..]
            .windows(3)
            .position(|w| w == [0x48, 0x8b, 0x87])
            .unwrap();
    bad[load + 3] = 16; // following cell outside view but inside backing owner
    assert!(model_closed_o0_partial_shared_slice_elf(&bad, FUEL, &m.emission.model).is_err());
    assert!(model_closed_o0_shared_slice_elf(&fresh, FUEL, &m.emission.model).is_err());
    let mut catalog = m.emission.model.clone();
    for op in &mut catalog.ops {
        if let SharedSliceOp::Borrow { start, length, .. } = op {
            *start = *length;
            break;
        }
    }
    assert!(model_closed_o0_partial_shared_slice_elf(&fresh, FUEL, &catalog).is_err());
    m.observed.reads[0].start = 0;
    assert!(m.check_binding(&proof).is_err());
    m.observed.reads[0].start = 1;
    m.check_binding(&proof).unwrap();
}

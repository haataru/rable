//! Private fixed-exclusive-array mutation slice. Exactly one read of the old
//! scalar followed by one literal/captured-literal write, one original
//! exclusive fixed-array formal. No generalized/escaping reference route.
use super::{
    asm::{
        AscendingArray, Assembler, FrameLayout, FunctionId, Register, SharedArrayCell,
        link_functions,
    },
    fixed_shared_array::{Region, literal, scalar_stage, source_value, wire},
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{
    BinOp, CheckKind, Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty,
};
use rable_semantics::{
    FixedExclusiveArrayObservation, FixedExclusiveArrayOp, FixedExclusiveArrayPlan,
    FixedExclusiveEvent, FixedSharedArrayOp, Outcome, Value, compare_model_return, execute,
    model_closed_o0_fixed_exclusive_array, reference_fixed_exclusive_array_effect,
};
use std::collections::{BTreeMap, BTreeSet};

const FUEL: u64 = 100_000;
fn err(s: &str) -> String {
    format!("private fixed exclusive array O0: {s}")
}
fn ae(e: super::asm::AsmError) -> String {
    err(&e.to_string())
}
fn word(t: &Ty) -> Result<WordKind, String> {
    WordKind::from_ty(t).map_err(|why| err(&format!("{why:?}")))
}
fn no_precondition(f: &Function) -> bool {
    f.requires
        .iter()
        .all(|e| e.ty == Ty::Bool && e.kind == ExprKind::Bool(true))
}
fn check_bound(predicate: &Expr, index: &Expr, len: usize) -> bool {
    let lit = |v| Expr {
        ty: index.ty.clone(),
        kind: ExprKind::Int(v),
    };
    let bin = |o, a, b| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(o, Box::new(a), Box::new(b)),
    };
    *predicate
        == bin(
            BinOp::And,
            bin(BinOp::Ge, index.clone(), lit(0)),
            bin(BinOp::Lt, index.clone(), lit(len as i128)),
        )
}
#[derive(Debug)]
struct SourcePlan<'p> {
    proof: &'p VerifiedProgram,
    root: usize,
    leaf: usize,
    formal: usize,
    len: usize,
    index: usize,
    write_index: usize,
    write_word: u64,
    frame: FrameLayout,
    ops: Vec<FixedExclusiveArrayOp>,
    result: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeafValue {
    Old,
    Literal(u64),
}
fn index_bound(index: &Expr, len: usize, adjacent: Option<&Expr>) -> Result<usize, String> {
    let ExprKind::Int(n) = index.kind else {
        return Err(err("constant source index required"));
    };
    if !matches!(index.ty, Ty::I64 | Ty::U64)
        || !adjacent.is_some_and(|p| check_bound(p, index, len))
    {
        return Err(err("exact adjacent original proved Bounds"));
    }
    usize::try_from(n)
        .ok()
        .filter(|&i| i < len)
        .ok_or_else(|| err("index outside original owner"))
}
fn leaf_index(
    proof: &VerifiedProgram,
    f: &Function,
) -> Result<(usize, usize, usize, usize, u64), String> {
    let [formal] = f.params.as_slice() else {
        return Err(err("exact one exclusive formal required"));
    };
    if !f.total
        || !no_precondition(f)
        || f.blocks.len() != 1
        || f.entry != 0
        || f.locals.len() > 256
        || f.blocks[0].statements.len() > 4096
        || proof.block_unreachable(&f.name, 0)
    {
        return Err(err("leaf closed straight shape"));
    }
    let decl = f.locals.get(*formal).ok_or_else(|| err("formal absent"))?;
    let (elem, len, mode) = decl
        .ty
        .borrowed_array()
        .ok_or_else(|| err("fixed array reference required"))?;
    if !mode || decl.mutable || !(1..=64).contains(&len) || &f.ret != elem {
        return Err(err("exclusive fixed scalar nonempty leaf required"));
    }
    word(elem)?;
    if f.locals
        .iter()
        .enumerate()
        .any(|(i, l)| i != *formal && &l.ty != elem)
    {
        return Err(err("leaf scalar aliases must retain element type"));
    }
    let mut values = BTreeMap::new();
    let mut read = None;
    let mut write = None;
    let mut adjacent = None;
    let mut checks = BTreeSet::new();
    for s in &f.blocks[0].statements {
        match s {
            Statement::Check {
                id,
                kind,
                predicate,
                ..
            } if checks.insert(*id) && proof.check_proved(&f.name, *id) => {
                adjacent = (*kind == CheckKind::Bounds).then_some(predicate);
                continue;
            }
            Statement::Assign {
                place: Place::Local(id),
                value,
            } if *id != *formal
                && f.locals.get(*id).is_some_and(|l| &l.ty == elem)
                && &value.ty == elem =>
            {
                let v = match &value.kind {
                    ExprKind::Local(from) => *values
                        .get(from)
                        .ok_or_else(|| err("uninitialized literal or old alias"))?,
                    ExprKind::Index(base, index) => {
                        let ExprKind::Deref(reference) = &base.kind else {
                            return Err(err("leaf read requires exact exclusive origin"));
                        };
                        if reference.kind != ExprKind::Local(*formal)
                            || reference.ty != decl.ty
                            || base.ty != Ty::Array(Box::new(elem.clone()), len)
                            || read.is_some()
                            || write.is_some()
                        {
                            return Err(err("leaf requires one old read before write"));
                        }
                        read = Some(index_bound(index, len, adjacent)?);
                        LeafValue::Old
                    }
                    _ => LeafValue::Literal(literal(value)?),
                };
                values.insert(*id, v);
            }
            Statement::Assign {
                place: Place::DerefIndex { local, index },
                value,
            } if *local == *formal && &value.ty == elem && read.is_some() && write.is_none() => {
                let rhs = match value.kind {
                    ExprKind::Local(from) => match values.get(&from) {
                        Some(LeafValue::Literal(word)) => *word,
                        _ => {
                            return Err(err(
                                "first write requires original literal/captured literal",
                            ));
                        }
                    },
                    _ => literal(value)?,
                };
                write = Some((index_bound(index, len, adjacent)?, rhs));
            }
            _ => return Err(err("unsupported original leaf operation")),
        }
        adjacent = None;
    }
    let Terminator::Return(e) = &f.blocks[0].terminator else {
        return Err(err("leaf requires return"));
    };
    if &e.ty != elem
        || !matches!(e.kind,ExprKind::Local(id) if values.get(&id)==Some(&LeafValue::Old))
    {
        return Err(err("leaf result must retain old source scalar"));
    }
    let (write_index, write_word) = write.ok_or_else(|| err("one original write required"))?;
    Ok((
        *formal,
        len,
        read.ok_or_else(|| err("one original read required"))?,
        write_index,
        write_word,
    ))
}
fn ordinary_stage(op: FixedSharedArrayOp) -> Result<FixedExclusiveArrayOp, String> {
    Ok(match op {
        FixedSharedArrayOp::Immediate { slot, word } => {
            FixedExclusiveArrayOp::Immediate { slot, word }
        }
        FixedSharedArrayOp::Move { from, to } => FixedExclusiveArrayOp::Move { from, to },
        _ => {
            return Err(err(
                "shared borrow cannot become exclusive source operation",
            ));
        }
    })
}
fn plan(proof: &VerifiedProgram) -> Result<SourcePlan<'_>, String> {
    let p = proof.program();
    if p.functions.len() != 2 {
        return Err(err("two exact original functions required"));
    }
    // Existing native shape/alias rules are independent of the legacy emitter.
    crate::shared_ref::validate(p)?;
    let root = p
        .functions
        .iter()
        .position(|f| f.name == "main")
        .ok_or_else(|| err("original main absent"))?;
    let leaf = 1 - root;
    let f = &p.functions[root];
    let g = &p.functions[leaf];
    if !f.verified
        || !f.total
        || !f.params.is_empty()
        || !no_precondition(f)
        || f.blocks.len() != 1
        || f.entry != 0
        || f.locals.len() > 256
        || proof.block_unreachable(&f.name, 0)
        || g.name == "main"
    {
        return Err(err("closed straight original root shape"));
    }
    word(&f.ret)?;
    let (formal, len, index, write_index, write_word) = leaf_index(proof, g)?;
    let formal_ty = &g.locals[formal].ty;
    let (elem, _, _) = formal_ty
        .borrowed_array()
        .ok_or_else(|| err("formal shape"))?;
    let mut regions = vec![];
    let mut total = 0usize;
    let mut stage = 0usize;
    for l in &f.locals {
        let (n, array) = if let Ty::Array(t, n) = &l.ty {
            word(t)?;
            if *n == 0 || *n > 64 {
                return Err(err("first root nonempty fixed array bound"));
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
            .ok_or_else(|| err("root frame local extent"))?;
    }
    let frame = FrameLayout::new(
        total
            .checked_add(stage)
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("root stage bank budget"))?,
    )
    .map_err(ae)?;
    let mut ops = vec![];
    let mut init = BTreeSet::new();
    let mut checks = BTreeSet::new();
    let mut adjacent = None;
    let mut calls = 0usize;
    if f.blocks[0].statements.len() > 4096 {
        return Err(err("stored statement budget"));
    }
    for (statement, s) in f.blocks[0].statements.iter().enumerate() {
        match s {
            Statement::Check {
                id,
                kind,
                predicate,
                ..
            } if checks.insert(*id) && proof.check_proved(&f.name, *id) => {
                adjacent = (*kind == CheckKind::Bounds).then_some(predicate);
                continue;
            }
            Statement::Assign {
                place: Place::Local(id),
                value,
            } => {
                let local = f
                    .locals
                    .get(*id)
                    .ok_or_else(|| err("root destination absent"))?;
                if local.ty != value.ty {
                    return Err(err("root destination type differs"));
                }
                let r = regions[*id];
                if r.array {
                    match &value.kind {
                        ExprKind::Array(xs) => {
                            let Ty::Array(t, n) = &local.ty else {
                                unreachable!()
                            };
                            if *n != xs.len() || xs.iter().any(|e| &e.ty != t.as_ref()) {
                                return Err(err("array constructor exact type/extent"));
                            }
                            for (i, x) in xs.iter().enumerate() {
                                ops.push(ordinary_stage(scalar_stage(
                                    x,
                                    f,
                                    &regions,
                                    &init,
                                    total + i,
                                )?)?);
                            }
                        }
                        ExprKind::Local(source)
                            if f.locals.get(*source).is_some_and(|l| l.ty == local.ty)
                                && init.contains(source) =>
                        {
                            for i in 0..r.len {
                                ops.push(FixedExclusiveArrayOp::Move {
                                    from: regions[*source].slot(i)?,
                                    to: total + i,
                                });
                            }
                        }
                        _ => return Err(err("unsupported root array value")),
                    }
                    // Snapshot complete logical source words before any owner
                    // write, then publish to the same ascending backing region.
                    for i in 0..r.len {
                        ops.push(FixedExclusiveArrayOp::Move {
                            from: total + i,
                            to: r.slot(i)?,
                        });
                    }
                } else if let ExprKind::Index(base, index) = &value.kind {
                    let ExprKind::Local(owner) = base.kind else {
                        return Err(err("root owner read origin"));
                    };
                    let Ty::Array(t, n) = &base.ty else {
                        return Err(err("root owner read type"));
                    };
                    if !init.contains(&owner)
                        || f.locals.get(owner).is_none_or(|l| l.ty != base.ty)
                        || t.as_ref() != &value.ty
                    {
                        return Err(err("root exact owner read type or initialization"));
                    }
                    let i = index_bound(index, *n, adjacent)?;
                    ops.push(FixedExclusiveArrayOp::OwnerRead {
                        statement,
                        owner,
                        first: regions[owner].first,
                        len: *n,
                        index: i,
                        dest: r.slot(0)?,
                    });
                } else {
                    ops.push(ordinary_stage(scalar_stage(
                        value,
                        f,
                        &regions,
                        &init,
                        r.slot(0)?,
                    )?)?);
                }
                init.insert(*id);
            }
            Statement::Call {
                dest,
                function,
                args,
            } if function == &g.name && args.len() == 1 => {
                let a = &args[0];
                let ExprKind::Borrow {
                    local,
                    mutable: true,
                } = a.kind
                else {
                    return Err(err("exact direct exclusive rooted borrow required"));
                };
                let owner = f
                    .locals
                    .get(local)
                    .ok_or_else(|| err("root lender absent"))?;
                if a.ty != *formal_ty
                    || !owner.mutable
                    || owner.ty != Ty::Array(Box::new(elem.clone()), len)
                    || !init.contains(&local)
                    || f.locals.get(*dest).is_none_or(|l| l.ty != g.ret)
                {
                    return Err(err(
                        "exact original source borrow/destination identity differs",
                    ));
                }
                let r = regions[local];
                ops.push(FixedExclusiveArrayOp::Borrow {
                    statement,
                    owner: local,
                    first: r.first,
                    len: r.len,
                    dest: regions[*dest].slot(0)?,
                });
                calls += 1;
                init.insert(*dest);
            }
            _ => return Err(err("unsupported original stored root operation")),
        }
        adjacent = None;
        if ops.len() > 16_384 {
            return Err(err("root operation budget"));
        }
    }
    let Terminator::Return(e) = &f.blocks[0].terminator else {
        return Err(err("root return absent"));
    };
    let ExprKind::Local(result) = e.kind else {
        return Err(err("first root returns exact scalar local"));
    };
    if e.ty != f.ret
        || f.locals.get(result).is_none_or(|l| l.ty != e.ty)
        || !init.contains(&result)
        || calls == 0
    {
        return Err(err("root return/source call not retained"));
    }
    Ok(SourcePlan {
        proof,
        root,
        leaf,
        formal,
        len,
        index,
        write_index,
        write_word,
        frame,
        ops,
        result: regions[result].slot(0)?,
    })
}
#[derive(Debug, Eq, PartialEq)]
struct Emission {
    original: Program,
    formal: usize,
    text: Vec<u8>,
    model: FixedExclusiveArrayPlan,
}
fn emit(p: &SourcePlan<'_>) -> Result<Emission, String> {
    use Register::Rax;
    let mut root = Assembler::new();
    root.prologue(p.frame).map_err(ae)?;
    let mut calls = vec![];
    for op in &p.ops {
        match *op {
            FixedExclusiveArrayOp::Immediate { slot, word } => {
                root.mov_imm(Rax, word).map_err(ae)?;
                root.store(p.frame.slot(slot).map_err(ae)?, Rax)
                    .map_err(ae)?;
            }
            FixedExclusiveArrayOp::Move { from, to } => {
                root.load(Rax, p.frame.slot(from).map_err(ae)?)
                    .map_err(ae)?;
                root.store(p.frame.slot(to).map_err(ae)?, Rax).map_err(ae)?;
            }
            FixedExclusiveArrayOp::OwnerRead {
                first,
                len,
                index,
                dest,
                ..
            } => {
                let owner = AscendingArray::new(p.frame, first, len).map_err(ae)?;
                root.load(Rax, owner.cell(index).map_err(ae)?).map_err(ae)?;
                root.store(p.frame.slot(dest).map_err(ae)?, Rax)
                    .map_err(ae)?;
            }
            FixedExclusiveArrayOp::Borrow {
                first, len, dest, ..
            } => {
                root.shared_array_argument(AscendingArray::new(p.frame, first, len).map_err(ae)?)
                    .map_err(ae)?;
                let site = root.call_local(FunctionId::new(p.leaf)).map_err(ae)?;
                calls.push(site);
                root.store(p.frame.slot(dest).map_err(ae)?, Rax)
                    .map_err(ae)?;
            }
        }
    }
    root.load(Rax, p.frame.slot(p.result).map_err(ae)?)
        .map_err(ae)?;
    root.epilogue().map_err(ae)?;
    let mut leaf = Assembler::new();
    leaf.prologue(FrameLayout::new(0).map_err(ae)?)
        .map_err(ae)?;
    leaf.shared_array_cell(SharedArrayCell::new(p.len, p.index).map_err(ae)?)
        .map_err(ae)?;
    leaf.mov_imm(Register::Rcx, p.write_word).map_err(ae)?;
    leaf.fixed_exclusive_array_store(p.len, p.write_index)
        .map_err(ae)?;
    leaf.epilogue().map_err(ae)?;
    let (text, ranges, sites) = link_functions(
        vec![
            root.finish_relocatable(FunctionId::new(p.root))
                .map_err(ae)?,
            leaf.finish_relocatable(FunctionId::new(p.leaf))
                .map_err(ae)?,
        ],
        FunctionId::new(p.root),
    )
    .map_err(ae)?
    .into_parts();
    let [a, b] = ranges.as_slice() else {
        return Err(err("exact linked source ranges"));
    };
    if a.function != FunctionId::new(p.root)
        || a.start != 0
        || a.end != b.start
        || b.function != FunctionId::new(p.leaf)
        || b.end != text.len()
        || sites.len() != calls.len()
        || sites.iter().zip(&calls).any(|(s, c)| {
            s.caller != a.function
                || s.target != b.function
                || s.local_opcode_offset != c.opcode_offset
                || s.local_return_offset != c.return_offset
        })
    {
        return Err(err("exact linked source call metadata differs"));
    }
    Ok(Emission {
        original: p.proof.program().clone(),
        formal: p.formal,
        text,
        model: FixedExclusiveArrayPlan {
            frame_words: p.frame.slot_count(),
            original_root: p.root,
            original_helper: p.leaf,
            helper_offset: b.start,
            helper_len: p.len,
            helper_index: p.index,
            helper_write_index: p.write_index,
            helper_write_word: p.write_word,
            ops: p.ops.clone(),
            result_slot: p.result,
        },
    })
}
// Source trace independent of machine allocation, instruction/PC catalogue,
// or the lowering plan. Execute the body through the existing interpreter,
// retaining its successful exclusive post-value instead of contract guesses.
fn source_trace(proof: &VerifiedProgram) -> Result<(Outcome, Vec<FixedExclusiveEvent>), String> {
    let p = proof.program();
    let root = p
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("source root absent"))?;
    let leaf = p
        .functions
        .iter()
        .find(|f| f.name != "main")
        .ok_or_else(|| err("source helper absent"))?;
    let mut read = None;
    let mut write = None;
    for stmt in &leaf.blocks[0].statements {
        if let Statement::Assign { place, value } = stmt {
            if let ExprKind::Index(_, idx) = &value.kind {
                let ExprKind::Int(n) = idx.kind else {
                    return Err(err("source relative read index"));
                };
                if read
                    .replace(usize::try_from(n).map_err(|_| err("source read index range"))?)
                    .is_some()
                {
                    return Err(err("source multiple reads"));
                }
            }
            if let Place::DerefIndex { index, .. } = place {
                let ExprKind::Int(n) = index.kind else {
                    return Err(err("source relative write index"));
                };
                if write
                    .replace(usize::try_from(n).map_err(|_| err("source write index range"))?)
                    .is_some()
                {
                    return Err(err("source multiple writes"));
                }
            }
        }
    }
    let read_index = read.ok_or_else(|| err("source read absent"))?;
    let write_index = write.ok_or_else(|| err("source write absent"))?;
    let mut values = vec![None; root.locals.len()];
    let mut events = vec![];
    for (statement, s) in root.blocks[0].statements.iter().enumerate() {
        match s {
            Statement::Check { .. } => {}
            Statement::Assign {
                place: Place::Local(dest),
                value,
            } => {
                if let ExprKind::Index(base, idx) = &value.kind {
                    let ExprKind::Local(owner) = base.kind else {
                        return Err(err("source root read owner"));
                    };
                    let ExprKind::Int(n) = idx.kind else {
                        return Err(err("source root read index"));
                    };
                    let index = usize::try_from(n).map_err(|_| err("root read index range"))?;
                    let Some(Value::Array(cells)) = &values[owner] else {
                        return Err(err("source root owner absent"));
                    };
                    let v = cells
                        .get(index)
                        .ok_or_else(|| err("source root read outside owner"))?
                        .clone();
                    let words = cells.iter().map(wire).collect::<Result<Vec<_>, _>>()?;
                    events.push(FixedExclusiveEvent::OwnerRead {
                        statement,
                        owner,
                        words,
                        index,
                        result: wire(&v)?,
                    });
                    values[*dest] = Some(v);
                } else {
                    values[*dest] = Some(source_value(value, &values)?);
                }
            }
            Statement::Call {
                dest,
                function,
                args,
            } if function == &leaf.name && args.len() == 1 => {
                let ExprKind::Borrow {
                    local,
                    mutable: true,
                } = args[0].kind
                else {
                    return Err(err("source direct exclusive owner"));
                };
                let Some(Value::Array(cells)) = &values[local] else {
                    return Err(err("source uninitialized owner"));
                };
                let before = cells.iter().map(wire).collect::<Result<Vec<_>, _>>()?;
                let (v, post) = reference_fixed_exclusive_array_effect(p, function, cells, FUEL)?;
                let after = post.iter().map(wire).collect::<Result<Vec<_>, _>>()?;
                let result = wire(&v)?;
                if before.get(read_index) != Some(&result)
                    || after.len() != before.len()
                    || write_index >= before.len()
                    || before
                        .iter()
                        .zip(&after)
                        .enumerate()
                        .any(|(i, (old, new))| i != write_index && old != new)
                {
                    return Err(err("source exact exclusive effect/old value differs"));
                }
                events.push(FixedExclusiveEvent::Mutation {
                    statement,
                    owner: local,
                    before,
                    after,
                    read_index,
                    write_index,
                    result,
                });
                values[local] = Some(Value::Array(post));
                values[*dest] = Some(v);
            }
            _ => return Err(err("source root statement unsupported")),
        }
    }
    let Terminator::Return(e) = &root.blocks[0].terminator else {
        return Err(err("source root return absent"));
    };
    let outcome = execute(p, "main", &[], FUEL);
    if outcome != Outcome::Returned(source_value(e, &values)?) {
        return Err(err(
            "full source outcome differs from concrete effect sequence",
        ));
    }
    Ok((outcome, events))
}
fn candidate(proof: &VerifiedProgram) -> Result<(Emission, Vec<u8>), String> {
    let e = emit(&plan(proof)?)?;
    let image = super::image(&super::Text::new(e.text.clone(), 0)?)?;
    Ok((e, image))
}
fn observe(
    proof: &VerifiedProgram,
    e: &Emission,
    bytes: &[u8],
) -> Result<FixedExclusiveArrayObservation, String> {
    if emit(&plan(proof)?)? != *e || bytes.get(193..) != Some(e.text.as_slice()) {
        return Err(err("retained source/emission identity"));
    }
    let actual = model_closed_o0_fixed_exclusive_array(bytes, FUEL, &e.model)?;
    let (outcome, events) = source_trace(proof)?;
    if actual.events != events {
        return Err(err("complete source owner/call/read chronology differs"));
    }
    compare_model_return(&outcome, &actual.elf)?;
    Ok(actual)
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
    const DISTINCT: &str = "
      #[total] fn update(r:&mut [i16;2])->i16
        ensures{result==old(*r)[1] && (*r)[0]==-1001 && (*r)[1]==old(*r)[1]}
      {let before:i16=(*r)[1];let marker:i16=-1001;(*r)[0]=marker;return before;}
      #[verified] #[total] fn main()->i16 ensures{result==-1001}{
        let mut a:[i16;2]=[1,32767];let mut b:[i16;2]=[2,-32768];
        let first:i16=update(&mut a);let second:i16=update(&mut b);let again:i16=update(&mut a);
        let peer:i16=a[1];return b[0];
      }";
    const OLD: &str = "
      #[total] fn set(r:&mut [u64;1])->u64
        ensures{result==old(*r)[0] && (*r)[0]==73}
      {let before:u64=(*r)[0];(*r)[0]=73;return before;}
      #[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{
        let mut a:[u64;1]=[18446744073709551615];return set(&mut a);
      }";
    #[test]
    fn exact_old_scalar_write_and_repeated_distinct_owner_chronology() {
        let p = proof(DISTINCT);
        let (e, b) = candidate(&p).unwrap();
        let a = observe(&p, &e, &b).unwrap();
        let marker = (-1001i64) as u64;
        let signed = (-32768i64) as u64;
        assert_eq!(a.elf.exit_arg, marker);
        let [
            FixedExclusiveEvent::Mutation {
                owner: x,
                before: first,
                after: first_after,
                read_index: 1,
                write_index: 0,
                result: 32767,
                ..
            },
            FixedExclusiveEvent::Mutation {
                owner: y,
                before: second,
                after: second_after,
                read_index: 1,
                write_index: 0,
                result,
                ..
            },
            FixedExclusiveEvent::Mutation {
                owner: z,
                before: again,
                after: again_after,
                read_index: 1,
                write_index: 0,
                result: 32767,
                ..
            },
            FixedExclusiveEvent::OwnerRead {
                owner: peer,
                words: peer_words,
                index: 1,
                result: 32767,
                ..
            },
            FixedExclusiveEvent::OwnerRead {
                owner: out,
                words: out_words,
                index: 0,
                result: out_word,
                ..
            },
        ] = a.events.as_slice()
        else {
            panic!("unexpected chronology: {:?}", a.events)
        };
        assert_ne!(x, y);
        assert_eq!(x, z);
        assert_eq!(x, peer);
        assert_eq!(y, out);
        assert_eq!(first, &[1, 32767]);
        assert_eq!(first_after, &[marker, 32767]);
        assert_eq!(second, &[2, signed]);
        assert_eq!(second_after, &[marker, signed]);
        assert_eq!(*result, signed);
        assert_eq!(again, first_after);
        assert_eq!(again_after, first_after);
        assert_eq!(peer_words, first_after);
        assert_eq!(out_words, second_after);
        assert_eq!(*out_word, marker);
        assert_eq!(candidate(&p).unwrap(), (e, b));
    }
    #[test]
    fn same_old_return_wrong_store_and_source_owner_rejected() {
        let p = proof(OLD);
        let (e, b) = candidate(&p).unwrap();
        let observed = observe(&p, &e, &b).unwrap();
        assert_eq!(observed.elf.exit_arg, u64::MAX);
        assert!(matches!(observed.events.as_slice(),
            [FixedExclusiveEvent::Mutation{before,after,read_index:0,write_index:0,result:u64::MAX,..}]
            if before==&[u64::MAX]&&after==&[73]));
        // Read instead of store preserves the old return register; it
        // nevertheless changes no owner cell and must not validate.
        let site = 193 + e.model.helper_offset + 4 + 7 + 10;
        let mut bad = b.clone();
        bad[site + 1] = 0x8b;
        assert!(model_closed_o0_fixed_exclusive_array(&bad, FUEL, &e.model).is_err());
        let mut bad = b.clone();
        bad[site + 3] ^= 8;
        assert!(model_closed_o0_fixed_exclusive_array(&bad, FUEL, &e.model).is_err());
        let mut bad = b.clone();
        bad[site - 8] ^= 1;
        assert!(model_closed_o0_fixed_exclusive_array(&bad, FUEL, &e.model).is_err());
        let mut wrong = e.model.clone();
        wrong.helper_write_index = wrong.helper_len;
        assert!(model_closed_o0_fixed_exclusive_array(&b, FUEL, &wrong).is_err());
        let mut e = e;
        let Some(FixedExclusiveArrayOp::Borrow { owner, .. }) = e
            .model
            .ops
            .iter_mut()
            .find(|o| matches!(o, FixedExclusiveArrayOp::Borrow { .. }))
        else {
            panic!("missing source call")
        };
        *owner += 1;
        assert!(observe(&p, &e, &b).is_err());
    }
    #[test]
    fn original_valid_read_only_dynamic_and_two_write_shapes_remain_unadmitted() {
        let shared = proof(
            "
          #[total] fn get(a:&[i16;1])->i16 ensures{result==(*a)[0]}{return (*a)[0];}
          #[verified] #[total] fn main()->i16 ensures{result==7}{
            let a:[i16;1]=[7];return get(&a);}
        ",
        );
        assert!(crate::shared_ref::validate(shared.program()).is_ok());
        assert!(candidate(&shared).is_err());
        let dynamic = proof(
            "
          #[total] fn get(a:&mut [i16])->i16 requires{0<(*a).len()}
            ensures{result==old(*a)[0] && (*a).len()==old(*a).len() && (*a)[0]==73}
          {let before:i16=(*a)[0];(*a)[0]=73;return before;}
          #[verified] #[total] fn main()->i16 ensures{result==7}{
            let mut a:[i16;1]=[7];return get(&mut a[0..1]);}
        ",
        );
        assert!(crate::shared_ref::validate(dynamic.program()).is_ok());
        assert!(candidate(&dynamic).is_err());
        let two = proof(
            "
          #[total] fn get(a:&mut [u64;2])->u64
            ensures{result==old(*a)[0]&&(*a)[0]==73&&(*a)[1]==19}
          {let before:u64=(*a)[0];(*a)[0]=73;(*a)[1]=19;return before;}
          #[verified] #[total] fn main()->u64 ensures{result==7}{
            let mut a:[u64;2]=[7,8];return get(&mut a);}
        ",
        );
        assert!(crate::shared_ref::validate(two.program()).is_ok());
        assert!(candidate(&two).is_err());
    }
}

//! Private first fixed shared-array source slice. One original closed root,
//! one total read-only leaf, one fixed shared array parameter, direct constant
//! source index. Other reference and call shapes remain explicitly unsupported.
use super::{
    asm::{
        AscendingArray, Assembler, FrameLayout, FunctionId, Register, SharedArrayCell,
        link_functions,
    },
    word_width::{MathValue, WordKind},
};
use rable_logic::VerifiedProgram;
use rable_mir::{
    BinOp, CheckKind, Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty,
};
use rable_semantics::{
    FixedSharedArrayObservation, FixedSharedArrayOp, FixedSharedArrayPlan, FixedSharedRead,
    Outcome, Value, compare_model_return, execute, model_closed_o0_fixed_shared_array,
};
use std::collections::BTreeSet;

const FUEL: u64 = 100_000;
fn err(s: &str) -> String {
    format!("private fixed shared array O0: {s}")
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Region {
    pub(super) first: usize,
    pub(super) len: usize,
    pub(super) array: bool,
}
impl Region {
    pub(super) fn slot(self, i: usize) -> Result<usize, String> {
        if i >= self.len {
            return Err(err("logical array lane out of extent"));
        }
        Ok(if self.array {
            self.first + self.len - 1 - i
        } else {
            self.first
        })
    }
}
#[derive(Debug)]
struct SourcePlan<'p> {
    proof: &'p VerifiedProgram,
    root: usize,
    leaf: usize,
    formal: usize,
    len: usize,
    index: usize,
    frame: FrameLayout,
    ops: Vec<FixedSharedArrayOp>,
    result: usize,
}
fn leaf_index(proof: &VerifiedProgram, f: &Function) -> Result<(usize, usize, usize), String> {
    let [formal] = f.params.as_slice() else {
        return Err(err("exact one shared formal required"));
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
    if mode || decl.mutable || len == 0 || &f.ret != elem {
        return Err(err("shared fixed scalar nonempty leaf required"));
    }
    for (i, l) in f.locals.iter().enumerate() {
        if i != *formal && &l.ty != elem {
            return Err(err("leaf payload aliases must retain exact element type"));
        }
    }
    let mut origin = BTreeSet::new();
    let mut selected = None;
    let mut adjacent = None;
    let mut checks = BTreeSet::new();
    let access = |e: &Expr, adjacent: Option<&Expr>| -> Result<usize, String> {
        if &e.ty != elem {
            return Err(err("original borrowed load type differs"));
        }
        let ExprKind::Index(base, index) = &e.kind else {
            return Err(err("leaf requires original fixed array load"));
        };
        let ExprKind::Deref(reference) = &base.kind else {
            return Err(err("leaf reference origin differs"));
        };
        if reference.ty != decl.ty
            || reference.kind != ExprKind::Local(*formal)
            || base.ty != Ty::Array(Box::new(elem.clone()), len)
            || !matches!(index.ty, Ty::I64 | Ty::U64)
        {
            return Err(err("leaf exact original type/origin differs"));
        }
        let ExprKind::Int(n) = index.kind else {
            return Err(err("first leaf requires constant index"));
        };
        let i = usize::try_from(n)
            .ok()
            .filter(|&i| i < len)
            .ok_or_else(|| err("leaf constant outside fixed owner extent"))?;
        if !adjacent.is_some_and(|p| check_bound(p, index, len)) {
            return Err(err("exact original adjacent proved Bounds required"));
        }
        Ok(i)
    };
    for s in &f.blocks[0].statements {
        match s {
            Statement::Check {
                id,
                kind,
                predicate,
                ..
            } if checks.insert(*id) && proof.check_proved(&f.name, *id) => {
                adjacent = (*kind == CheckKind::Bounds).then_some(predicate);
            }
            Statement::Assign {
                place: Place::Local(id),
                value,
            } if *id != *formal && f.locals.get(*id).is_some_and(|l| &l.ty == elem) => {
                match value.kind {
                    ExprKind::Local(from) if origin.contains(&from) && &value.ty == elem => {
                        origin.insert(*id);
                    }
                    _ => {
                        if selected.is_some() {
                            return Err(err("one original leaf read only"));
                        }
                        selected = Some(access(value, adjacent)?);
                        origin.insert(*id);
                    }
                }
                adjacent = None;
            }
            _ => return Err(err("unsupported leaf stored operation")),
        }
    }
    let Terminator::Return(e) = &f.blocks[0].terminator else {
        return Err(err("leaf return absent"));
    };
    let index = match e.kind {
        ExprKind::Local(id) if origin.contains(&id) && &e.ty == elem => {
            selected.ok_or_else(|| err("leaf read absent"))?
        }
        _ if selected.is_none() => access(e, adjacent)?,
        _ => return Err(err("leaf return not exact original borrowed word")),
    };
    Ok((*formal, len, index))
}
pub(super) fn literal(e: &Expr) -> Result<u64, String> {
    let k = word(&e.ty)?;
    match e.kind {
        ExprKind::Int(n) => k.encode(MathValue::Integer(n)),
        ExprKind::Bool(b) => k.encode(MathValue::Bool(b)),
        _ => return Err(err("only scalar source literal/local")),
    }
    .map_err(|why| err(&format!("literal {why:?}")))
}
pub(super) fn scalar_stage(
    e: &Expr,
    root: &Function,
    regions: &[Region],
    init: &BTreeSet<usize>,
    to: usize,
) -> Result<FixedSharedArrayOp, String> {
    if let ExprKind::Local(id) = e.kind {
        if root.locals.get(id).is_none_or(|l| l.ty != e.ty)
            || !init.contains(&id)
            || regions[id].array
        {
            return Err(err("scalar local original role/uninitialized"));
        }
        return Ok(FixedSharedArrayOp::Move {
            from: regions[id].slot(0)?,
            to,
        });
    }
    Ok(FixedSharedArrayOp::Immediate {
        slot: to,
        word: literal(e)?,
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
    let (formal, len, index) = leaf_index(proof, g)?;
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
            if *n == 0 || *n > 256 {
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
    let mut calls = 0usize;
    if f.blocks[0].statements.len() > 4096 {
        return Err(err("stored statement budget"));
    }
    for (statement, s) in f.blocks[0].statements.iter().enumerate() {
        match s {
            Statement::Check { id, .. }
                if checks.insert(*id) && proof.check_proved(&f.name, *id) => {}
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
                                ops.push(scalar_stage(x, f, &regions, &init, total + i)?);
                            }
                        }
                        ExprKind::Local(source)
                            if f.locals.get(*source).is_some_and(|l| l.ty == local.ty)
                                && init.contains(source) =>
                        {
                            for i in 0..r.len {
                                ops.push(FixedSharedArrayOp::Move {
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
                        ops.push(FixedSharedArrayOp::Move {
                            from: total + i,
                            to: r.slot(i)?,
                        });
                    }
                } else {
                    ops.push(scalar_stage(value, f, &regions, &init, r.slot(0)?)?);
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
                    mutable: false,
                } = a.kind
                else {
                    return Err(err("exact direct shared rooted borrow required"));
                };
                let owner = f
                    .locals
                    .get(local)
                    .ok_or_else(|| err("root lender absent"))?;
                if a.ty != *formal_ty
                    || owner.ty != Ty::Array(Box::new(elem.clone()), len)
                    || !init.contains(&local)
                    || f.locals.get(*dest).is_none_or(|l| l.ty != g.ret)
                {
                    return Err(err(
                        "exact original source borrow/destination identity differs",
                    ));
                }
                let r = regions[local];
                ops.push(FixedSharedArrayOp::Borrow {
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
    model: FixedSharedArrayPlan,
}
fn emit(p: &SourcePlan<'_>) -> Result<Emission, String> {
    use Register::Rax;
    let mut root = Assembler::new();
    root.prologue(p.frame).map_err(ae)?;
    let mut calls = vec![];
    for op in &p.ops {
        match *op {
            FixedSharedArrayOp::Immediate { slot, word } => {
                root.mov_imm(Rax, word).map_err(ae)?;
                root.store(p.frame.slot(slot).map_err(ae)?, Rax)
                    .map_err(ae)?;
            }
            FixedSharedArrayOp::Move { from, to } => {
                root.load(Rax, p.frame.slot(from).map_err(ae)?)
                    .map_err(ae)?;
                root.store(p.frame.slot(to).map_err(ae)?, Rax).map_err(ae)?;
            }
            FixedSharedArrayOp::Borrow {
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
        model: FixedSharedArrayPlan {
            frame_words: p.frame.slot_count(),
            original_root: p.root,
            original_helper: p.leaf,
            helper_offset: b.start,
            helper_len: p.len,
            helper_index: p.index,
            ops: p.ops.clone(),
            result_slot: p.result,
        },
    })
}
// Independent narrow root trace in source Values (no physical frame layout,
// emitter or machine plan). Use the existing original MIR interpretation for
// each actual helper call and the full root result.
pub(super) fn source_value(e: &Expr, locals: &[Option<Value>]) -> Result<Value, String> {
    let v = match (&e.ty, &e.kind) {
        (_, ExprKind::Local(id)) => {
            return locals
                .get(*id)
                .cloned()
                .flatten()
                .ok_or_else(|| err("source uninitialized local"));
        }
        (Ty::I8, ExprKind::Int(n)) => Value::I8(i8::try_from(*n).map_err(|_| err("source i8"))?),
        (Ty::I16, ExprKind::Int(n)) => {
            Value::I16(i16::try_from(*n).map_err(|_| err("source i16"))?)
        }
        (Ty::I32, ExprKind::Int(n)) => {
            Value::I32(i32::try_from(*n).map_err(|_| err("source i32"))?)
        }
        (Ty::I64, ExprKind::Int(n)) => {
            Value::I64(i64::try_from(*n).map_err(|_| err("source i64"))?)
        }
        (Ty::U8, ExprKind::Int(n)) => Value::U8(u8::try_from(*n).map_err(|_| err("source u8"))?),
        (Ty::U16, ExprKind::Int(n)) => {
            Value::U16(u16::try_from(*n).map_err(|_| err("source u16"))?)
        }
        (Ty::U32, ExprKind::Int(n)) => {
            Value::U32(u32::try_from(*n).map_err(|_| err("source u32"))?)
        }
        (Ty::U64, ExprKind::Int(n)) => {
            Value::U64(u64::try_from(*n).map_err(|_| err("source u64"))?)
        }
        (Ty::Bool, ExprKind::Bool(b)) => Value::Bool(*b),
        (Ty::Array(_, n), ExprKind::Array(xs)) if *n == xs.len() => Value::Array(
            xs.iter()
                .map(|x| source_value(x, locals))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        _ => return Err(err("source trace unsupported value")),
    };
    Ok(v)
}
pub(super) fn wire(v: &Value) -> Result<u64, String> {
    Ok(match *v {
        Value::I8(n) => n as u64,
        Value::I16(n) => n as u64,
        Value::I32(n) => n as u64,
        Value::I64(n) => n as u64,
        Value::U8(n) => u64::from(n),
        Value::U16(n) => u64::from(n),
        Value::U32(n) => u64::from(n),
        Value::U64(n) => n,
        Value::Bool(b) => u64::from(b),
        _ => return Err(err("non-scalar independent source wire")),
    })
}
fn source_trace(proof: &VerifiedProgram) -> Result<(Outcome, Vec<FixedSharedRead>), String> {
    let p = proof.program();
    let root = p
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("source main absent"))?;
    let helper = p
        .functions
        .iter()
        .find(|f| f.name != "main")
        .ok_or_else(|| err("source helper absent"))?;
    // Independently identify the original leaf's sole fixed dereference,
    // from original source expressions, not the emitted frame or call plan.
    let mut index = None;
    let candidates = helper.blocks[0]
        .statements
        .iter()
        .filter_map(|s| match s {
            Statement::Assign { value, .. } => Some(value),
            _ => None,
        })
        .chain(match &helper.blocks[0].terminator {
            Terminator::Return(e) => Some(e),
            _ => None,
        });
    for e in candidates {
        if let ExprKind::Index(_, idx) = &e.kind
            && let ExprKind::Int(i) = idx.kind
        {
            let i = usize::try_from(i).map_err(|_| err("source index"))?;
            if index.replace(i).is_some() {
                return Err(err("source multiple reads"));
            }
        }
    }
    let index = index.ok_or_else(|| err("source read absent"))?;
    let mut values = vec![None; root.locals.len()];
    let mut reads = vec![];
    for (statement, s) in root.blocks[0].statements.iter().enumerate() {
        match s {
            Statement::Check { .. } => {}
            Statement::Assign {
                place: Place::Local(id),
                value,
            } => {
                values[*id] = Some(source_value(value, &values)?);
            }
            Statement::Call {
                dest,
                function,
                args,
            } if function == &helper.name && args.len() == 1 => {
                let ExprKind::Borrow {
                    local,
                    mutable: false,
                } = args[0].kind
                else {
                    return Err(err("source direct shared origin"));
                };
                let Some(Value::Array(cells)) = &values[local] else {
                    return Err(err("source borrowed owner uninitialized"));
                };
                let words = cells.iter().map(wire).collect::<Result<Vec<_>, _>>()?;
                let outcome = execute(p, function, &[Value::SharedArray(cells.clone())], FUEL);
                let Outcome::Returned(v) = outcome else {
                    return Err(err("source helper interpretation incomplete"));
                };
                let result = wire(&v)?;
                if words.get(index) != Some(&result) {
                    return Err(err("source original leaf read differs"));
                }
                reads.push(FixedSharedRead {
                    statement,
                    owner: local,
                    words,
                    index,
                    result,
                });
                values[*dest] = Some(v);
            }
            _ => return Err(err("source trace unsupported statement")),
        }
    }
    let Terminator::Return(e) = &root.blocks[0].terminator else {
        return Err(err("source return absent"));
    };
    let outcome = execute(p, "main", &[], FUEL);
    if outcome != Outcome::Returned(source_value(e, &values)?) {
        return Err(err("full source trace return disagrees"));
    }
    Ok((outcome, reads))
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
) -> Result<FixedSharedArrayObservation, String> {
    if emit(&plan(proof)?)? != *e || bytes.get(193..) != Some(e.text.as_slice()) {
        return Err(err("retained source/emission identity"));
    }
    let actual = model_closed_o0_fixed_shared_array(bytes, FUEL, &e.model)?;
    let (outcome, reads) = source_trace(proof)?;
    if actual.reads != reads {
        return Err(err("complete source owner/call/read chronology differs"));
    }
    compare_model_return(&outcome, &actual.elf)?;
    Ok(actual)
}

/// The normal experimental feature retains the same immutable own emission
/// and independently observed original proof shape as the private gate.
/// No caller-provided metadata or artifact bytes can select this route.
#[cfg(feature = "own-o0-experimental")]
#[derive(Debug)]
pub(super) struct Candidate {
    emission: Emission,
    bytes: Vec<u8>,
}
#[cfg(feature = "own-o0-experimental")]
impl Candidate {
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let (emission, bytes) = candidate(proof)?;
        Ok(Self { emission, bytes })
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        let (emission, bytes) = candidate(proof)?;
        if emission != self.emission || bytes != self.bytes {
            return Err(err("exact original proof and retained whole image differ"));
        }
        Ok(())
    }
    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
    ) -> Result<FixedSharedArrayObservation, String> {
        observe(proof, &self.emission, &self.bytes)
    }
}

#[test]
fn exact_original_fixed_shared_ascending_owner_and_repeated_peer_reads() {
    fn proof(src: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    let p = proof(
        "#[total] fn read(a:&[u64;3])->u64 ensures{result==(*a)[1]}{return (*a)[1];}
      #[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{
         let a:[u64;3]=[1,73,3]; let b:[u64;3]=[4,18446744073709551615,6];
         let x:u64=read(&a); let y:u64=read(&b); return read(&b);
      }",
    );
    let (e, b) = candidate(&p).unwrap();
    let actual = observe(&p, &e, &b).unwrap();
    assert_eq!(actual.elf.exit_arg, u64::MAX);
    assert_eq!(
        actual
            .reads
            .iter()
            .map(|r| r.words.clone())
            .collect::<Vec<_>>(),
        [vec![1, 73, 3], vec![4, u64::MAX, 6], vec![4, u64::MAX, 6]]
    );
    assert_eq!(
        actual.reads.iter().map(|r| r.result).collect::<Vec<_>>(),
        [73, u64::MAX, u64::MAX]
    );
    let other=proof("#[total] fn read(a:&[u64;3])->u64 ensures{result==(*a)[2]}{return (*a)[2];}
      #[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{let a:[u64;3]=[1,73,18446744073709551615];return read(&a);}");
    assert!(observe(&other, &e, &b).is_err());
    let mut bad = b.clone();
    let ptr = 193
        + e.text
            .windows(3)
            .position(|w| w == [0x48, 0x8d, 0xbd])
            .unwrap();
    bad[ptr + 3] ^= 8;
    assert!(model_closed_o0_fixed_shared_array(&bad, FUEL, &e.model).is_err());
    let mut bad = b.clone();
    bad[193 + e.model.helper_offset + 7] ^= 8;
    assert!(model_closed_o0_fixed_shared_array(&bad, FUEL, &e.model).is_err());
    let mut wrong = e.model.clone();
    wrong.helper_index = wrong.helper_len;
    assert!(model_closed_o0_fixed_shared_array(&b, FUEL, &wrong).is_err());
}

#[test]
fn exact_twenty_cell_copy_owner_bool_and_narrow_capability_bounds() {
    fn proof(src: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    let p = proof(
        "#[total] fn read(a:&[i16;20])->i16 ensures{result==(*a)[19]}{return (*a)[19];}
      #[verified] #[total] fn main()->i16 ensures{result==32767}{
        let a:[i16;20]=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,32767];
        let b:[i16;20]=a; return read(&b);
      }",
    );
    let (e, b) = candidate(&p).unwrap();
    let actual = observe(&p, &e, &b).unwrap();
    assert_eq!(actual.elf.exit_arg, 32767);
    assert_eq!(
        actual.reads[0].words,
        (0..19).chain([32767]).collect::<Vec<_>>()
    );
    let p=proof("#[total] fn read(a:&[bool;2])->bool ensures{result==(*a)[0]}{return (*a)[0];}
      #[verified] #[total] fn main()->bool ensures{result}{let a:[bool;2]=[true,false];return read(&a);}");
    let (e, b) = candidate(&p).unwrap();
    assert_eq!(observe(&p, &e, &b).unwrap().reads[0].words, [1, 0]);
    let frame = FrameLayout::new(4).unwrap();
    assert!(AscendingArray::new(frame, 0, 0).is_err());
    assert!(AscendingArray::new(frame, 2, 3).is_err());
    let owner = AscendingArray::new(frame, 0, 4).unwrap();
    assert_eq!(owner.cell(0).unwrap().displacement(), -32);
    assert_eq!(owner.cell(3).unwrap().displacement(), -8);
    assert!(owner.cell(4).is_err());
    assert!(SharedArrayCell::new(3, 3).is_err());
    assert!(SharedArrayCell::new(0, 0).is_err());
}

#[test]
fn existing_reference_policy_does_not_authorize_other_leaf_or_source_identity() {
    fn proof(src: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    let shared = proof("#[total] fn read(a:&[i16;2])->i16 ensures{result==(*a)[1]}{return (*a)[1];}
      #[verified] #[total] fn main()->i16 ensures{result==73}{let a:[i16;2]=[4,73];return read(&a);}");
    let (mut actual, bytes) = candidate(&shared).unwrap();
    let site = actual
        .model
        .ops
        .iter_mut()
        .find(|op| matches!(op, FixedSharedArrayOp::Borrow { .. }))
        .unwrap();
    let FixedSharedArrayOp::Borrow { owner, .. } = site else {
        unreachable!()
    };
    *owner = owner.checked_add(1).unwrap();
    assert!(observe(&shared, &actual, &bytes).is_err());
    let exclusive = proof("#[total] fn read(a:&mut [i16;2])->i16 ensures{result==old(*a)[1] && (*a)[0]==old(*a)[0] && (*a)[1]==old(*a)[1]}{return (*a)[1];}
      #[verified] #[total] fn main()->i16 ensures{result==73}{let mut a:[i16;2]=[4,73];return read(&mut a);}");
    assert!(crate::shared_ref::validate(exclusive.program()).is_ok());
    assert!(candidate(&exclusive).is_err());
    let dynamic = proof("#[total] fn read(a:&[i16;2],idx:u64)->i16 requires{idx<2} ensures{result==old(*a)[idx]}{return (*a)[idx];}
      #[verified] #[total] fn main()->i16 ensures{result==73}{let a:[i16;2]=[4,73];return read(&a,1);}");
    assert!(crate::shared_ref::validate(dynamic.program()).is_ok());
    assert!(candidate(&dynamic).is_err());
}

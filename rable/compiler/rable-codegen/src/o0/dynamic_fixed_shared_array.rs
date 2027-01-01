//! Exact original closed two-formal fixed shared-array runtime-index
//! profile. Source-only planner and independent decoded observer; no
//! general reference ABI, mutable/escaping reference or native authority.
use super::{
    asm::{AscendingArray, Assembler, FrameLayout, FunctionId, Register, link_functions},
    experimental::OwnO0Error,
    fixed_shared_array::{Region, scalar_stage, source_value, wire},
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{
    BinOp, CheckKind, Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty,
};
use rable_semantics::{
    DynamicFixedSharedArrayPlan, FixedSharedArrayObservation, FixedSharedArrayOp, FixedSharedRead,
    Outcome, Value, compare_model_return, execute, model_closed_o0_dynamic_fixed_shared_array,
};
use std::collections::{BTreeMap, BTreeSet};

const FUEL: u64 = 100_000;
fn err(s: &str) -> String {
    format!("dynamic fixed shared array O0: {s}")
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
fn exact_bound(e: &Expr, index: &Expr, len: usize) -> bool {
    let n = |v| Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(v),
    };
    let bin = |o, a, b| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(o, Box::new(a), Box::new(b)),
    };
    *e == bin(
        BinOp::And,
        bin(BinOp::Ge, index.clone(), n(0)),
        bin(BinOp::Lt, index.clone(), n(len as i128)),
    )
}
#[derive(Debug)]
struct SourcePlan<'p> {
    proof: &'p VerifiedProgram,
    root: usize,
    leaf: usize,
    formal: usize,
    index_formal: usize,
    len: usize,
    frame: FrameLayout,
    ops: Vec<FixedSharedArrayOp>,
    index_slots: BTreeMap<usize, usize>,
    result: usize,
}
fn leaf_index(proof: &VerifiedProgram, f: &Function) -> Result<(usize, usize, usize), String> {
    let [formal, index_formal] = f.params.as_slice() else {
        return Err(err("exact shared owner and u64 index formals in order"));
    };
    if !f.total
        || f.blocks.len() != 1
        || f.entry != 0
        || f.locals.len() > 256
        || f.blocks[0].statements.len() > 4096
        || proof.block_unreachable(&f.name, 0)
    {
        return Err(err("closed straight original leaf"));
    }
    let decl = f
        .locals
        .get(*formal)
        .ok_or_else(|| err("owner formal absent"))?;
    let index_decl = f
        .locals
        .get(*index_formal)
        .ok_or_else(|| err("index formal absent"))?;
    let (elem, len, mode) = decl
        .ty
        .borrowed_array()
        .ok_or_else(|| err("exact fixed shared array formal"))?;
    if mode
        || decl.mutable
        || index_decl.mutable
        || index_decl.ty != Ty::U64
        || !(1..=256).contains(&len)
        || &f.ret != elem
    {
        return Err(err("exact nonempty scalar owner or immutable u64 formal"));
    }
    word(elem)?;
    let original_index = Expr {
        ty: Ty::U64,
        kind: ExprKind::Local(*index_formal),
    };
    // The source requires the exact original fixed-array bound. Its RHS
    // may be the canonical literal extent or the original dereferenced
    // owner's Len expression; no unrelated contract substitution.
    let [pre] = f.requires.as_slice() else {
        return Err(err("one original index precondition"));
    };
    let ExprKind::Binary(BinOp::Lt, lo, hi) = &pre.kind else {
        return Err(err("original index < owner bound"));
    };
    let origin = |base: &Expr| {
        base.ty == Ty::Array(Box::new(elem.clone()), len)
            && matches!(&base.kind,ExprKind::Deref(reference) if reference.kind==ExprKind::Local(*formal)&&reference.ty==decl.ty)
    };
    let rhs = hi.ty == Ty::U64
        && (hi.kind == ExprKind::Int(len as i128)
            || matches!(&hi.kind,ExprKind::Len(base)if origin(base)));
    if pre.ty != Ty::Bool || **lo != original_index || !rhs {
        return Err(err("exact fixed source index precondition"));
    }
    if f.locals
        .iter()
        .enumerate()
        .any(|(i, l)| i != *formal && i != *index_formal && &l.ty != elem)
    {
        return Err(err("source leaf local type differs"));
    }
    let mut values = BTreeSet::new();
    let mut checked = BTreeSet::new();
    let mut selected = false;
    let mut adjacent = None;
    let access = |e: &Expr, bound: Option<&Expr>| -> Result<(), String> {
        let ExprKind::Index(base, index) = &e.kind else {
            return Err(err("exact original dynamic borrowed read"));
        };
        if &e.ty != elem
            || !origin(base)
            || **index != original_index
            || !bound.is_some_and(|p| exact_bound(p, index, len))
        {
            return Err(err(
                "exact proved original source index and adjacent Bounds",
            ));
        }
        Ok(())
    };
    for s in &f.blocks[0].statements {
        match s {
            Statement::Check {
                id,
                kind,
                predicate,
                ..
            } if checked.insert(*id) && proof.check_proved(&f.name, *id) => {
                adjacent = (*kind == CheckKind::Bounds).then_some(predicate);
            }
            Statement::Assign {
                place: Place::Local(id),
                value,
            } if *id != *formal
                && *id != *index_formal
                && f.locals.get(*id).is_some_and(|l| &l.ty == elem)
                && &value.ty == elem =>
            {
                if !matches!(value.kind,ExprKind::Local(from)if values.contains(&from)) {
                    if selected {
                        return Err(err("one original dynamic leaf read only"));
                    }
                    access(value, adjacent)?;
                    selected = true;
                }
                values.insert(*id);
                adjacent = None;
            }
            _ => return Err(err("unsupported dynamic fixed shared leaf statement")),
        }
    }
    let Terminator::Return(e) = &f.blocks[0].terminator else {
        return Err(err("leaf return absent"));
    };
    if matches!(e.kind,ExprKind::Local(id)if values.contains(&id)&&&e.ty==elem) {
        if !selected {
            return Err(err("leaf source read absent"));
        }
    } else {
        if selected {
            return Err(err("leaf return not exact original selected word"));
        }
        access(e, adjacent)?;
    }
    Ok((*formal, *index_formal, len))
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
    let (formal, index_formal, len) = leaf_index(proof, g)?;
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
            .and_then(|n| n.checked_add(1))
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("root stage bank budget"))?,
    )
    .map_err(ae)?;
    let mut ops = vec![];
    let mut init = BTreeSet::new();
    let mut checks = BTreeSet::new();
    let mut calls = 0usize;
    let mut index_slots = BTreeMap::new();
    let index_slot = total + stage;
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
            } if function == &g.name && args.len() == 2 => {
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
                if args[1].ty != Ty::U64 {
                    return Err(err("exact original unsigned runtime index"));
                }
                ops.push(scalar_stage(&args[1], f, &regions, &init, index_slot)?);
                if index_slots.insert(statement, index_slot).is_some() {
                    return Err(err("duplicate original index site"));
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
        index_formal,
        index_slots,
        frame,
        ops,
        result: regions[result].slot(0)?,
    })
}

#[derive(Debug, Eq, PartialEq)]
struct Emission {
    original: Program,
    formal: usize,
    index_formal: usize,
    text: Vec<u8>,
    model: DynamicFixedSharedArrayPlan,
}
fn emit(p: &SourcePlan<'_>) -> Result<Emission, String> {
    use Register::{Rax, Rsi};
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
                statement,
                first,
                len,
                dest,
                ..
            } => {
                root.shared_array_argument(AscendingArray::new(p.frame, first, len).map_err(ae)?)
                    .map_err(ae)?;
                let slot = *p
                    .index_slots
                    .get(&statement)
                    .ok_or_else(|| err("source index role absent"))?;
                root.load(Rsi, p.frame.slot(slot).map_err(ae)?)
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
    let trap = leaf.new_label().map_err(ae)?;
    leaf.fixed_shared_array_dynamic_cell(p.len, trap)
        .map_err(ae)?;
    leaf.epilogue().map_err(ae)?;
    leaf.bind(trap).map_err(ae)?;
    leaf.trap().map_err(ae)?;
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
        index_formal: p.index_formal,
        text,
        model: DynamicFixedSharedArrayPlan {
            frame_words: p.frame.slot_count(),
            original_root: p.root,
            original_helper: p.leaf,
            helper_offset: b.start,
            helper_len: p.len,
            index_slots: p.index_slots.clone(),
            ops: p.ops.clone(),
            result_slot: p.result,
        },
    })
}

// Independent logical source trace. No machine frame, call index slot or
// emitter facts. Original interpreter receives the original full owner and
// runtime index expression for every call and the complete root is replayed.
fn source_trace(proof: &VerifiedProgram) -> Result<(Outcome, Vec<FixedSharedRead>), String> {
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
        .ok_or_else(|| err("source leaf absent"))?;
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
            } if function == &leaf.name && args.len() == 2 => {
                let ExprKind::Borrow {
                    local,
                    mutable: false,
                } = args[0].kind
                else {
                    return Err(err("source exact owner origin"));
                };
                let Some(Value::Array(cells)) = &values[local] else {
                    return Err(err("source owner absent"));
                };
                let Value::U64(raw) = source_value(&args[1], &values)? else {
                    return Err(err("source index type"));
                };
                let index = usize::try_from(raw)
                    .ok()
                    .filter(|&i| i < cells.len())
                    .ok_or_else(|| err("source index outside owner"))?;
                let words = cells.iter().map(wire).collect::<Result<Vec<_>, _>>()?;
                let Outcome::Returned(v) = execute(
                    p,
                    function,
                    &[Value::SharedArray(cells.clone()), Value::U64(raw)],
                    FUEL,
                ) else {
                    return Err(err("source helper interpretation incomplete"));
                };
                let result = wire(&v)?;
                if words.get(index) != Some(&result) {
                    return Err(err("source selected cell mismatch"));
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
            _ => return Err(err("source root shape")),
        }
    }
    let Terminator::Return(e) = &root.blocks[0].terminator else {
        return Err(err("source root result"));
    };
    let outcome = execute(p, "main", &[], FUEL);
    if outcome != Outcome::Returned(source_value(e, &values)?) {
        return Err(err("source root outcome differs"));
    }
    Ok((outcome, reads))
}
fn candidate(proof: &VerifiedProgram) -> Result<(Emission, Vec<u8>), String> {
    let e = emit(&plan(proof)?)?;
    let bytes = super::image(&super::Text::new(e.text.clone(), 0)?)?;
    Ok((e, bytes))
}
fn observe(
    proof: &VerifiedProgram,
    e: &Emission,
    bytes: &[u8],
) -> Result<FixedSharedArrayObservation, String> {
    if emit(&plan(proof)?)? != *e || bytes.get(193..) != Some(e.text.as_slice()) {
        return Err(err("retained original emission differs"));
    }
    let actual = model_closed_o0_dynamic_fixed_shared_array(bytes, FUEL, &e.model)?;
    let (outcome, reads) = source_trace(proof)?;
    if actual.reads != reads {
        return Err(err("original dynamic owner/index/read chronology differs"));
    }
    compare_model_return(&outcome, &actual.elf)?;
    Ok(actual)
}
/// Original proof-bound bounded two-formal model data, not a publication,
/// host process or general external-call authority.
pub struct OwnO0DynamicFixedSharedModel<'p> {
    proof: &'p VerifiedProgram,
    emission: Emission,
    bytes: Box<[u8]>,
    observed: FixedSharedArrayObservation,
}
impl std::fmt::Debug for OwnO0DynamicFixedSharedModel<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0DynamicFixedSharedModel")
            .field("byte_len", &self.bytes.len())
            .field("observation", &self.observed)
            .finish_non_exhaustive()
    }
}
impl OwnO0DynamicFixedSharedModel<'_> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn observation(&self) -> &FixedSharedArrayObservation {
        &self.observed
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(OwnO0Error::BindingRejected(err(
                "detached original dynamic shared proof",
            )));
        }
        if observe(proof, &self.emission, &self.bytes).map_err(OwnO0Error::BindingRejected)?
            != self.observed
        {
            return Err(OwnO0Error::BindingRejected(err(
                "retained dynamic shared observation differs",
            )));
        }
        Ok(())
    }
}
/// Explicit opt-in; existing FixedSharedArray, slice and other own routes
/// remain disjoint. No legacy fallback.
pub fn model_experimental_own_o0_dynamic_fixed_shared_array(
    proof: &VerifiedProgram,
) -> Result<OwnO0DynamicFixedSharedModel<'_>, OwnO0Error> {
    let (emission, bytes) = candidate(proof).map_err(OwnO0Error::RouteRejected)?;
    let observed = observe(proof, &emission, &bytes).map_err(OwnO0Error::ModelRejected)?;
    let model = OwnO0DynamicFixedSharedModel {
        proof,
        emission,
        bytes: bytes.into_boxed_slice(),
        observed,
    };
    model.check_binding(proof)?;
    Ok(model)
}

#[cfg(test)]
#[test]
fn original_dynamic_fixed_shared_exact_guard_stride_roles_and_word_report_reject_changes() {
    let src="#[total] fn read(a:&[i16;3],idx:u64)->i16 requires{idx<3} ensures{result==old(*a)[idx]}{return (*a)[idx];}
 #[verified] #[total] fn main()->i16 ensures{result==-32768}{let a:[i16;3]=[10,-32768,11];return read(&a,1);}";
    let lowered = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let proof = rable_logic::verify(&lowered).verified.unwrap();
    let mut m = model_experimental_own_o0_dynamic_fixed_shared_array(&proof).unwrap();
    let bytes = m.bytes.to_vec();
    let helper = 193 + m.emission.model.helper_offset;
    let guard = helper
        + m.emission.text[m.emission.model.helper_offset..]
            .windows(2)
            .position(|w| w == [0x0f, 0x83])
            .unwrap();
    let stride = helper
        + m.emission.text[m.emission.model.helper_offset..]
            .windows(4)
            .position(|w| w == [0x48, 0x8b, 0x04, 0xf7])
            .unwrap();
    let mut bad = bytes.clone();
    bad[guard + 1] = 0x82;
    assert!(model_closed_o0_dynamic_fixed_shared_array(&bad, FUEL, &m.emission.model).is_err());
    let mut bad = bytes.clone();
    bad[stride + 3] = 0xb7;
    assert!(model_closed_o0_dynamic_fixed_shared_array(&bad, FUEL, &m.emission.model).is_err());
    let mut bad = m.emission.model.clone();
    let FixedSharedArrayOp::Borrow {
        statement, first, ..
    } = *bad
        .ops
        .iter()
        .find(|o| matches!(o, FixedSharedArrayOp::Borrow { .. }))
        .unwrap()
    else {
        panic!()
    };
    bad.index_slots.insert(statement, first);
    assert!(model_closed_o0_dynamic_fixed_shared_array(&bytes, FUEL, &bad).is_err());
    m.observed.reads[0].index = 0;
    assert!(m.check_binding(&proof).is_err());
    m.observed.reads[0].index = 1;
    m.check_binding(&proof).unwrap();
}

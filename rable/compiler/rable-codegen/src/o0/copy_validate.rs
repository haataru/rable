//! Independent Copy source syntax, chronological semantics and decoded CPU
//! comparison. Never consumes emitter actions as expected values.
use super::{
    copy_emit::{CopyEmission, FillKind, RegionWitness, StageSite},
    copy_lower::ProjectionStep,
    width_lower::GuardSite,
    width_validate::expected_guard,
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{BinOp, CheckKind, Expr, ExprKind, Function, Place, Statement, Terminator, Ty};
use rable_semantics::{
    CopyMachineBlock, CopyMachineEvent, CopyMachineFill, CopyMachineFillKind,
    CopyMachineObservation, CopyMachinePlan, CopyMachineStage, CopyMachineTail,
    model_closed_o0_copy_elf,
};
use rable_semantics::{
    CopySourceEvent, CopySourceSite, Outcome, Value, WidthGuardKind, WidthGuardPlan,
    WidthGuardRegion, compare_model_return, execute, execute_closed_o0_copy, model_linux_elf,
};
use std::collections::BTreeMap;
pub(super) mod dynamic;
const FUEL: u64 = 100_000;
fn words(t: &Ty) -> Result<usize, String> {
    let n = match t {
        Ty::Record { fields, .. } => {
            let mut n = 0usize;
            for (_, ty) in fields {
                n = n
                    .checked_add(words(ty)?)
                    .ok_or("Copy record extent overflow")?;
            }
            if t.record_layout().is_none_or(|d| d.words != n) {
                return Err("Copy original nominal record layout differs".into());
            }
            n
        }
        Ty::Array(elem, n) => {
            let v = words(elem)?.checked_mul(*n).ok_or("Copy array extent")?;
            if *n > 32
                || matches!(elem.as_ref(), Ty::Record { .. })
                    && t.owned_record_array_layout().is_none_or(|d| d.words != v)
            {
                return Err("Copy original array layout differs".into());
            }
            v
        }
        _ if t.is_integer() || *t == Ty::Bool => 1,
        _ => return Err("Copy unsupported original type".into()),
    };
    if n > 32 {
        return Err("Copy original value size".into());
    }
    Ok(n)
}
fn local(f: &Function, offsets: &[usize], id: usize) -> Result<RegionWitness, String> {
    let ty = f.locals.get(id).ok_or("Copy local absent")?.ty.clone();
    Ok(RegionWitness {
        local: id,
        first_word: offsets[id],
        word_count: words(&ty)?,
        ty,
        path: vec![],
        whole: true,
    })
}
fn project(mut r: RegionWitness, p: ProjectionStep) -> Result<RegionWitness, String> {
    let (at, ty) = match (&r.ty, p) {
        (Ty::Record { fields, .. }, ProjectionStep::Field(i)) => {
            let ty = fields.get(i).ok_or("Copy field absent")?.1.clone();
            let at = fields[..i]
                .iter()
                .try_fold(0usize, |a, (_, t)| Ok::<_, String>(a + words(t)?))?;
            (at, ty)
        }
        (Ty::Array(elem, n), ProjectionStep::Element(i)) if i < *n => {
            (i * words(elem)?, elem.as_ref().clone())
        }
        _ => return Err("Copy projection original type differs".into()),
    };
    r.first_word += at;
    r.word_count = words(&ty)?;
    r.ty = ty;
    r.path.push(p);
    r.whole = false;
    Ok(r)
}
type Check<'a> = Option<(GuardSite, &'a Expr)>;
fn index_bound(index: &Expr, ty: &Ty, check: &mut Check<'_>) -> Result<(usize, GuardSite), String> {
    let Ty::Array(_, n) = ty else {
        return Err("Copy index base not array".into());
    };
    let ExprKind::Int(v) = index.kind else {
        return Err("Copy dynamic index".into());
    };
    let i = usize::try_from(v)
        .ok()
        .filter(|i| i < n)
        .ok_or("Copy constant bound")?;
    let (site, p) = check.take().ok_or("Copy bound check absent")?;
    let binary = |op, a, b| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    };
    let lit = |v| Expr {
        ty: index.ty.clone(),
        kind: ExprKind::Int(v),
    };
    if site.kind != CheckKind::Bounds
        || *p
            != binary(
                BinOp::And,
                binary(BinOp::Ge, index.clone(), lit(0)),
                binary(BinOp::Lt, index.clone(), lit(*n as i128)),
            )
    {
        return Err("Copy original constant bound predicate differs".into());
    }
    Ok((i, site))
}
fn projection(
    f: &Function,
    off: &[usize],
    e: &Expr,
    c: &mut Check<'_>,
    bounds: &mut Vec<GuardSite>,
) -> Result<RegionWitness, String> {
    let r = match &e.kind {
        ExprKind::Local(id) => local(f, off, *id)?,
        ExprKind::Field(base, i) => project(
            projection(f, off, base, c, bounds)?,
            ProjectionStep::Field(*i),
        )?,
        ExprKind::Index(base, ix) => {
            let r = projection(f, off, base, c, bounds)?;
            let (i, b) = index_bound(ix, &r.ty, c)?;
            bounds.push(b);
            project(r, ProjectionStep::Element(i))?
        }
        _ => return Err("Copy projection must be source local".into()),
    };
    if r.ty != e.ty {
        return Err("Copy original nominal projection differs".into());
    }
    Ok(r)
}
fn place(
    f: &Function,
    off: &[usize],
    p: &Place,
    c: &mut Check<'_>,
) -> Result<(RegionWitness, Option<GuardSite>), String> {
    let (id, path, ix) = match p {
        Place::Local(id) => (*id, &[][..], None),
        Place::Field { local, path } => (*local, path.as_slice(), None),
        Place::Index { local, index } => (*local, &[][..], Some(index)),
        Place::FieldIndex { local, path, index } => (*local, path.as_slice(), Some(index)),
        _ => return Err("Copy unsupported original place".into()),
    };
    let mut r = local(f, off, id)?;
    for &p in path {
        r = project(r, ProjectionStep::Field(p))?;
    }
    if let Some(ix) = ix {
        let (i, b) = index_bound(ix, &r.ty, c)?;
        return Ok((project(r, ProjectionStep::Element(i))?, Some(b)));
    }
    Ok((r, None))
}
fn scalar_reads(f: &Function, off: &[usize], e: &Expr, out: &mut Vec<usize>) -> Result<(), String> {
    match &e.kind {
        ExprKind::Local(id) => {
            let r = local(f, off, *id)?;
            if r.ty != e.ty || !e.ty.is_integer() && e.ty != Ty::Bool {
                return Err("Copy scalar reads non-scalar local".into());
            }
            out.push(r.first_word);
        }
        ExprKind::Binary(_, a, b) => {
            scalar_reads(f, off, a, out)?;
            scalar_reads(f, off, b, out)?;
        }
        ExprKind::Unary(_, a) | ExprKind::Cast(a) => scalar_reads(f, off, a, out)?,
        ExprKind::Int(_) | ExprKind::Bool(_) => (),
        _ => return Err("Copy scalar expression has unsupported projection".into()),
    }
    Ok(())
}
struct FillExpected {
    to: usize,
    words: usize,
    kind: FillKind,
    machine: CopyMachineFillKind,
}
#[derive(Default)]
struct Expected {
    fills: Vec<FillExpected>,
    bounds: Vec<GuardSite>,
    len_roots: Vec<usize>,
    guards: Vec<(GuardSite, WidthGuardKind)>,
    scratch: usize,
}
fn scratch_need(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Binary(_, a, b) => scratch_need(a).max(1 + scratch_need(b)),
        ExprKind::Unary(_, a) | ExprKind::Cast(a) => scratch_need(a),
        _ => 0,
    }
}
fn discover(
    f: &Function,
    off: &[usize],
    e: &Expr,
    c: &mut Check<'_>,
    to: usize,
    out: &mut Expected,
) -> Result<(), String> {
    let n = words(&e.ty)?;
    let (kind, machine) = match &e.kind {
        ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => {
            let r = projection(f, off, e, c, &mut out.bounds)?;
            let first = r.first_word;
            (FillKind::Copy(r), CopyMachineFillKind::Copy { from: first })
        }
        ExprKind::Record(values) | ExprKind::Array(values) => {
            let types = match &e.ty {
                Ty::Record { fields, .. } => fields.iter().map(|(_, t)| t).collect::<Vec<_>>(),
                Ty::Array(t, n) => vec![t.as_ref(); *n],
                _ => return Err("Copy constructor type".into()),
            };
            if types.len() != values.len() {
                return Err("Copy constructor extent".into());
            }
            let mut at = to;
            for (v, t) in values.iter().zip(types) {
                if &v.ty != t {
                    return Err("Copy constructor nominal element".into());
                }
                discover(f, off, v, &mut None, at, out)?;
                at += words(t)?;
            }
            return Ok(());
        }
        ExprKind::Len(base) => {
            let r = projection(f, off, base, c, &mut out.bounds)?;
            let Ty::Array(_, n) = r.ty else {
                return Err("Copy Len root not array".into());
            };
            if e.ty != Ty::U64 {
                return Err("Copy Len result sort".into());
            }
            out.len_roots.push(r.local);
            (
                FillKind::Immediate {
                    kind: WordKind::from_ty(&e.ty).map_err(|e| format!("{e:?}"))?,
                    bits: n as u64,
                },
                CopyMachineFillKind::Immediate(n as u64),
            )
        }
        ExprKind::Int(i) => {
            let (lo, hi) = e.ty.integer_bounds().ok_or("Copy literal integer sort")?;
            if *i < lo || *i > hi {
                return Err("Copy literal outside sort".into());
            }
            let bits = *i as u64;
            (
                FillKind::Immediate {
                    kind: WordKind::from_ty(&e.ty).map_err(|e| format!("{e:?}"))?,
                    bits,
                },
                CopyMachineFillKind::Immediate(bits),
            )
        }
        ExprKind::Bool(b) if e.ty == Ty::Bool => {
            let bits = u64::from(*b);
            (
                FillKind::Immediate {
                    kind: WordKind::Bool,
                    bits,
                },
                CopyMachineFillKind::Immediate(bits),
            )
        }
        ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(..) => {
            if let Some((check, g)) = expected_guard(e)? {
                let (site, _) = c.take().ok_or("Copy scalar source guard absent")?;
                if site.kind != check {
                    return Err("Copy scalar original guard kind".into());
                }
                out.guards.push((site, g));
            }
            out.scratch = out.scratch.max(scratch_need(e));
            let mut reads = vec![];
            scalar_reads(f, off, e, &mut reads)?;
            (
                FillKind::Scalar(WordKind::from_ty(&e.ty).map_err(|e| format!("{e:?}"))?),
                CopyMachineFillKind::Scalar { reads },
            )
        }
        _ => return Err("Copy unsupported source fill".into()),
    };
    out.fills.push(FillExpected {
        to,
        words: n,
        kind,
        machine,
    });
    Ok(())
}
fn site(x: StageSite) -> CopySourceSite {
    match x {
        StageSite::Assign { block, statement } => CopySourceSite::Assign { block, statement },
        StageSite::Branch { block } => CopySourceSite::Branch { block },
        StageSite::Return { block } => CopySourceSite::Return { block },
    }
}
fn witness(
    p: &VerifiedProgram,
    e: &CopyEmission,
) -> Result<(CopyMachinePlan, Vec<CopySourceSite>), String> {
    let [f] = p.program().functions.as_slice() else {
        return Err("Copy single original root".into());
    };
    if f.name != "main"
        || !f.params.is_empty()
        || !f.verified
        || !f.total
        || f.entry >= f.blocks.len()
        || f.blocks.len() != e.core.block_offsets.len()
        || f.requires
            .iter()
            .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
    {
        return Err("Copy original root shape".into());
    }
    if WordKind::from_ty(&f.ret).map_err(|e| format!("{e:?}"))? != e.core.result {
        return Err("Copy scalar return differs".into());
    }
    let mut off = vec![];
    let mut total = 0;
    for l in &f.locals {
        off.push(total);
        total += words(&l.ty)?;
    }
    if total != e.local_words {
        return Err("Copy original local bank differs".into());
    }
    let mut machine_blocks = vec![];
    let mut sites = vec![];
    let mut checks = BTreeMap::new();
    let mut guards = BTreeMap::new();
    let mut bounds = BTreeMap::new();
    let mut next = 0;
    let mut max_stage = 0;
    let mut max_scratch = 0;
    for (block, b) in f.blocks.iter().enumerate() {
        let mut stages = vec![];
        if p.block_unreachable(&f.name, block) {
            machine_blocks.push(CopyMachineBlock {
                stages,
                tail: CopyMachineTail::Dead,
            });
            continue;
        }
        let mut adjacent = None;
        let mut bind = |which: StageSite,
                        expr: &Expr,
                        destination: Option<RegionWitness>,
                        dst_bound: Option<GuardSite>,
                        check: &mut Check<'_>|
         -> Result<(), String> {
            let st = e.stages.get(next).ok_or("Copy missing original stage")?;
            let n = words(&expr.ty)?;
            max_stage = max_stage.max(n);
            let mut expected = Expected::default();
            discover(f, &off, expr, check, 0, &mut expected)?;
            max_scratch = max_scratch.max(expected.scratch);
            if st.site != which
                || st.ty != expr.ty
                || st.word_count != n
                || st.first_word != total
                || st.destination != destination
                || st.destination_bound != dst_bound
                || st.len_roots != expected.len_roots
                || st.bounds != expected.bounds
                || st.fills.len() != expected.fills.len()
                || st.commit_start != st.end
            {
                return Err("Copy source stage/nominal metadata differs".into());
            }
            if destination.as_ref().is_some_and(|d| d.ty != expr.ty) {
                return Err("Copy destination nominal type differs".into());
            }
            for (actual, expected) in st.fills.iter().zip(&expected.fills) {
                if actual.to != expected.to
                    || actual.word_count != expected.words
                    || actual.kind != expected.kind
                {
                    return Err("Copy source fill identity differs".into());
                }
            }
            for b in expected.bounds {
                if bounds
                    .insert((b.block, b.statement), (b, st.start, st.end))
                    .is_some()
                {
                    return Err("Copy repeated bound".into());
                }
            }
            if let Some(b) = dst_bound
                && bounds
                    .insert((b.block, b.statement), (b, st.commit_start, st.commit_end))
                    .is_some()
            {
                return Err("Copy repeated destination bound".into());
            }
            for (s, g) in expected.guards {
                if guards.insert((s.block, s.statement), (s, g)).is_some() {
                    return Err("Copy repeated scalar check".into());
                }
            }
            stages.push(CopyMachineStage {
                id: next,
                start: st.start,
                end: st.end,
                commit_end: st.commit_end,
                words: n,
                dest: destination.map(|d| d.first_word),
                fills: st
                    .fills
                    .iter()
                    .zip(expected.fills)
                    .map(|(a, x)| CopyMachineFill {
                        to: a.to,
                        words: a.word_count,
                        start: a.start,
                        end: a.end,
                        kind: x.machine,
                    })
                    .collect(),
            });
            sites.push(site(which));
            next += 1;
            Ok(())
        };
        for (statement, s) in b.statements.iter().enumerate() {
            match s {
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    let s = GuardSite {
                        block,
                        statement,
                        id: *id,
                        kind: *kind,
                    };
                    if !p.check_proved(&f.name, *id)
                        || checks.insert((block, statement), s).is_some()
                    {
                        return Err("Copy original check unproved".into());
                    }
                    adjacent = Some((s, predicate));
                }
                Statement::Assign { place: dst, value } => {
                    let mut c = adjacent.take();
                    let (dst, bound) = place(f, &off, dst, &mut c)?;
                    bind(
                        StageSite::Assign { block, statement },
                        value,
                        Some(dst),
                        bound,
                        &mut c,
                    )?;
                }
                _ => return Err("Copy unsupported source statement".into()),
            }
        }
        let tail = match &b.terminator {
            Terminator::Goto(to) => CopyMachineTail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                bind(
                    StageSite::Branch { block },
                    condition,
                    None,
                    None,
                    &mut adjacent,
                )?;
                CopyMachineTail::Branch(*then_block, *else_block)
            }
            Terminator::Return(expr) => {
                bind(StageSite::Return { block }, expr, None, None, &mut adjacent)?;
                CopyMachineTail::Return
            }
            _ => return Err("Copy unsupported live terminator".into()),
        };
        machine_blocks.push(CopyMachineBlock { stages, tail });
    }
    if next != e.stages.len() || max_stage != e.stage_words || max_scratch != e.scalar_words {
        return Err("Copy extra machine stage or bank extent".into());
    }
    let mut check_offsets = BTreeMap::new();
    for c in &e.core.check_sites {
        let key = (c.site.block, c.site.statement);
        if checks.remove(&key) != Some(c.site) || check_offsets.insert(key, c.offset).is_some() {
            return Err("Copy exact check site differs".into());
        }
    }
    if !checks.is_empty() {
        return Err("Copy missing original proof check".into());
    }
    let mut regions = vec![];
    for g in &e.core.guards {
        let key = (g.site.block, g.site.statement);
        if check_offsets.get(&key).is_none_or(|&at| at > g.start) {
            return Err("Copy guard before original check".into());
        }
        if g.site.kind == CheckKind::Bounds {
            if bounds.remove(&key) != Some((g.site, g.start, g.end)) || g.machine_guard {
                return Err("Copy constant bound metadata differs".into());
            }
        } else {
            let (s, kind) = guards.remove(&key).ok_or("Copy extra scalar guard")?;
            let runtime = match kind {
                WidthGuardKind::Add | WidthGuardKind::Sub | WidthGuardKind::Mul => false,
                WidthGuardKind::Cast { lower, upper, .. } => lower.is_some() || upper.is_some(),
                _ => true,
            };
            if g.site != s || g.machine_guard != runtime {
                return Err("Copy scalar guard witness differs".into());
            }
            regions.push(WidthGuardRegion {
                kind,
                start: g.start,
                end: g.end,
            });
        }
    }
    if !bounds.is_empty() || !guards.is_empty() {
        return Err("Copy missing source guard".into());
    }
    Ok((
        CopyMachinePlan {
            width: WidthGuardPlan {
                frame_bytes: e.core.frame_bytes as usize,
                block_offsets: e.core.block_offsets.clone(),
                trap_offset: e.core.trap_offset,
                guards: regions,
            },
            entry: f.entry,
            local_words: total,
            stage_words: e.stage_words,
            scalar_words: e.scalar_words,
            blocks: machine_blocks,
        },
        sites,
    ))
}
fn flatten(v: &Value, t: &Ty, out: &mut Vec<u64>) -> Result<(), String> {
    let bits = match (v, t) {
        (
            Value::Record { name, fields },
            Ty::Record {
                name: n,
                fields: ts,
            },
        ) if name == n && fields.len() == ts.len() => {
            for (v, (_, t)) in fields.iter().zip(ts) {
                flatten(v, t, out)?;
            }
            return Ok(());
        }
        (Value::Array(v), Ty::Array(t, n)) if v.len() == *n => {
            for v in v {
                flatten(v, t, out)?;
            }
            return Ok(());
        }
        (Value::I8(v), Ty::I8) => *v as u64,
        (Value::I16(v), Ty::I16) => *v as u64,
        (Value::I32(v), Ty::I32) => *v as u64,
        (Value::I64(v), Ty::I64) => *v as u64,
        (Value::U8(v), Ty::U8) => u64::from(*v),
        (Value::U16(v), Ty::U16) => u64::from(*v),
        (Value::U32(v), Ty::U32) => u64::from(*v),
        (Value::U64(v), Ty::U64) => *v,
        (Value::Bool(v), Ty::Bool) => u64::from(*v),
        _ => return Err("Copy original value nominal type differs".into()),
    };
    out.push(bits);
    Ok(())
}
fn flatten_frame(f: &Function, values: &[Option<Value>]) -> Result<Vec<Option<u64>>, String> {
    if values.len() != f.locals.len() {
        return Err("Copy source local trace extent".into());
    }
    let mut out = vec![];
    for (v, l) in values.iter().zip(&f.locals) {
        if let Some(v) = v {
            let mut lanes = vec![];
            flatten(v, &l.ty, &mut lanes)?;
            if lanes.len() != words(&l.ty)? {
                return Err("Copy source lane extent".into());
            }
            out.extend(lanes.into_iter().map(Some));
        } else {
            out.extend(std::iter::repeat_n(None, words(&l.ty)?));
        }
    }
    Ok(out)
}
pub(super) fn observe_emission(
    p: &VerifiedProgram,
    bytes: &[u8],
    e: &CopyEmission,
) -> Result<CopyMachineObservation, String> {
    if bytes.get(193..) != Some(e.core.bytes.as_slice()) {
        return Err("Copy retained bytes differ".into());
    }
    let (plan, sites) = witness(p, e)?;
    let (value, source) = execute_closed_o0_copy(p.program(), FUEL)?;
    let original = execute(p.program(), "main", &[], FUEL);
    if original != Outcome::Returned(value) {
        return Err("Copy original source trace return differs".into());
    }
    let actual = model_closed_o0_copy_elf(bytes, FUEL, &plan)?;
    let f = &p.program().functions[0];
    if actual.events.len() != source.len() {
        return Err("Copy original actual trace extent differs".into());
    }
    for (a, s) in actual.events.iter().zip(source) {
        match (a, s) {
            (CopyMachineEvent::Enter(a), CopySourceEvent::Enter(s)) if *a == s => (),
            (
                CopyMachineEvent::Stage {
                    id,
                    before,
                    rhs,
                    after,
                },
                CopySourceEvent::Stage {
                    site: s,
                    before: pre,
                    rhs: v,
                    after: post,
                },
            ) => {
                let st = e
                    .stages
                    .get(*id)
                    .ok_or("Copy actual unknown source stage")?;
                let mut expected = vec![];
                flatten(&v, &st.ty, &mut expected)?;
                if sites[*id] != s
                    || *before != flatten_frame(f, &pre)?
                    || *rhs != expected
                    || *after != flatten_frame(f, &post)?
                {
                    return Err("Copy actual full source stage/commit lane trace differs".into());
                }
            }
            _ => return Err("Copy actual source stage order differs".into()),
        }
    }
    compare_model_return(&original, &actual.elf)?;
    let Outcome::Returned(v) = original else {
        unreachable!()
    };
    let mut word = vec![];
    flatten(&v, &f.ret, &mut word)?;
    if word.as_slice() != [actual.elf.exit_arg]
        || actual.elf.exit != actual.elf.exit_arg as u8
        || model_linux_elf(bytes, FUEL)? != actual.elf
    {
        return Err("Copy full independent final word differs".into());
    }
    Ok(actual)
}

#[cfg(test)]
pub(super) fn validate_emission(
    p: &VerifiedProgram,
    bytes: &[u8],
    emission: &CopyEmission,
) -> Result<rable_semantics::ElfObservation, String> {
    Ok(observe_emission(p, bytes, emission)?.elf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::{Text, copy_emit::emit_copy, image};
    use std::{fs, os::unix::fs::PermissionsExt};
    fn proof(src: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(src).unwrap();
        let mir = rable_mir::lower(&ast).unwrap();
        let r = rable_logic::verify(&mir);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    const RECORD: &str = "struct Inner{x:i16,ok:bool} struct Root{left:Inner,right:Inner} #[verified] #[total] fn main()->i16 ensures{result==42}{let mut r:Root=new Root{left:new Inner{x:42,ok:true},right:new Inner{x:7,ok:false}};let copy:Root=r;r.right=r.left;r.left.x=9;return copy.left.x;}";
    const ARRAY: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;3]=[1,2,42];let b:[u64;3]=a;a[0]=b[2];return a[0];}";
    const SELF: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}";
    const SCALAR: &str = "struct P{a:u16,b:u16} #[verified] #[total] fn main()->u16 ensures{result==42}{let p:P=new P{a:40,b:2};let x:u16=p.a;let y:u16=p.b;return x+y;}";
    const EMPTY: &str = "#[verified] #[total] fn main()->u64 ensures{result==0}{let a:[u8;0]=[];let b:[u8;0]=a;return b.len();}";
    const RECORD_ARRAY: &str = "struct Cell{x:u16,valid:bool} struct State{cells:[Cell;2],tag:u8} #[verified] #[total] fn main()->u16 ensures{result==42}{let mut s:State=new State{cells:[new Cell{x:7,valid:false},new Cell{x:42,valid:true}],tag:1};s.cells[0]=s.cells[1];return s.cells[0].x;}";
    const BRANCH: &str = "struct P{x:i8,b:bool} struct Q{x:i8,b:bool} #[verified] #[total] fn main()->i8 ensures{result==-128}{let p:P=new P{x:-128,b:true};let q:Q=new Q{x:1,b:false};if p.b{return p.x;}else{return q.x;}}";
    #[test]
    fn actual_copy_full_stage_trace_original_and_old_backend() {
        for (src, want) in [
            (RECORD, 42),
            (ARRAY, 42),
            (SELF, 42),
            (SCALAR, 42),
            (EMPTY, 0),
            (RECORD_ARRAY, 42),
            (BRANCH, (-128i8) as u64),
        ] {
            let p = proof(src);
            let e = emit_copy(&p).unwrap();
            let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
            let a = validate_emission(&p, &bytes, &e).unwrap_or_else(|why| panic!("{src}: {why}"));
            assert_eq!(a.exit_arg, want);
            let d = tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap();
            let path = d.path().join("old-data");
            crate::emit_elf(&p, &path).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
            let bytes = fs::read(path).unwrap();
            let old = model_linux_elf(&bytes, FUEL).unwrap();
            compare_model_return(&execute(p.program(), "main", &[], FUEL), &old).unwrap();
            assert_eq!(a.exit_arg, old.exit_arg);
        }
    }
    #[test]
    fn same_result_wrong_projection_lane_and_empty_metadata_rejected() {
        let p = proof(RECORD);
        let mut e = emit_copy(&p).unwrap();
        let st = e
            .stages
            .iter()
            .flat_map(|s| &s.fills)
            .find(|fill| matches!(fill.kind, FillKind::Immediate { bits: 7, .. }))
            .unwrap();
        let at = st.start + 2;
        e.core.bytes[at] = 8;
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 42);
        assert!(validate_emission(&p, &bytes, &e).is_err());
        let mut e = emit_copy(&p).unwrap();
        let st = e
            .stages
            .iter()
            .flat_map(|s| &s.fills)
            .find(|fill| matches!(&fill.kind,FillKind::Copy(r)if r.word_count==4))
            .unwrap();
        let at = st.start + 14 + 3; // second lane load (unused Bool) points to adjacent lane
        let mut offset = [0; 4];
        offset.copy_from_slice(&e.core.bytes[at..at + 4]);
        let altered = i32::from_le_bytes(offset) - 8;
        e.core.bytes[at..at + 4].copy_from_slice(&altered.to_le_bytes());
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 42);
        assert!(
            validate_emission(&p, &bytes, &e)
                .unwrap_err()
                .contains("lane access")
        );
        let mut e = emit_copy(&p).unwrap();
        let st = e
            .stages
            .iter_mut()
            .flat_map(|s| &mut s.fills)
            .find(|fill| matches!(&fill.kind,FillKind::Copy(r)if !r.path.is_empty()))
            .unwrap();
        if let FillKind::Copy(r) = &mut st.kind {
            r.path[0] = ProjectionStep::Field(99);
        }
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert!(validate_emission(&p, &bytes, &e).is_err());
        let p = proof(EMPTY);
        let mut e = emit_copy(&p).unwrap();
        let id = e.stages.iter().position(|s| s.word_count == 0).unwrap();
        e.stages.remove(id);
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 0);
        assert!(validate_emission(&p, &bytes, &e).is_err());
    }
}

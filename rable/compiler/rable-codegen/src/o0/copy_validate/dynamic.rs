//! Independent dynamic Copy source identity and actual selected-lane trace.
use super::super::copy_emit::dynamic::{AccessWitness, DynamicDirection, DynamicEmission};
use super::*;
use rable_semantics::{CopyDynamicArm, CopyDynamicStage, model_closed_o0_dynamic_copy_elf};
struct Site {
    source: CopySourceSite,
    ty: Ty,
    index: Option<usize>,
}

fn dynamic_region(
    f: &Function,
    off: &[usize],
    array: RegionWitness,
    index: &Expr,
    suffix: Vec<usize>,
    check: &mut Check<'_>,
) -> Result<AccessWitness, String> {
    let Ty::Array(elem, n) = &array.ty else {
        return Err("dynamic original base not array".into());
    };
    let n = *n;
    let stride = words(elem)?;
    if !(1..=32).contains(&n) || stride == 0 || array.word_count != stride * n {
        return Err("dynamic original extent/stride".into());
    }
    let ExprKind::Local(id) = index.kind else {
        return Err("dynamic original index not local".into());
    };
    if !matches!(index.ty, Ty::I64 | Ty::U64) || f.locals.get(id).is_none_or(|l| l.ty != index.ty) {
        return Err("dynamic original full index sort".into());
    }
    let (site, pred) = check.take().ok_or("dynamic original Bounds absent")?;
    let lit = |v| Expr {
        ty: index.ty.clone(),
        kind: ExprKind::Int(v),
    };
    let binary = |op, a, b| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    };
    if site.kind != CheckKind::Bounds
        || *pred
            != binary(
                BinOp::And,
                binary(BinOp::Ge, index.clone(), lit(0)),
                binary(BinOp::Lt, index.clone(), lit(n as i128)),
            )
    {
        return Err("dynamic original full Bounds predicate differs".into());
    }
    let mut arms = vec![];
    for i in 0..n {
        let mut r = project(array.clone(), ProjectionStep::Element(i))?;
        for &s in &suffix {
            r = project(r, ProjectionStep::Field(s))?;
        }
        arms.push(r);
    }
    let ty = arms[0].ty.clone();
    Ok(AccessWitness {
        array,
        index_local: id,
        index_word: off[id],
        index_kind: WordKind::from_ty(&index.ty).map_err(|why| format!("{why:?}"))?,
        guard: site,
        length: n,
        stride,
        suffix,
        ty,
        arms,
    })
}
fn dynamic_access(
    f: &Function,
    off: &[usize],
    value: &Expr,
    dst: Option<&Place>,
    check: &mut Check<'_>,
) -> Result<Option<(AccessWitness, bool, Option<RegionWitness>)>, String> {
    let write = match dst {
        Some(Place::Index { local: id, index }) if matches!(index.kind, ExprKind::Local(_)) => {
            Some((local(f, off, *id)?, index))
        }
        Some(Place::FieldIndex {
            local: id,
            path,
            index,
        }) if matches!(index.kind, ExprKind::Local(_)) => {
            let mut array = local(f, off, *id)?;
            for &i in path {
                array = project(array, ProjectionStep::Field(i))?;
            }
            Some((array, index))
        }
        _ => None,
    };
    if let Some((array, index)) = write {
        if !f.locals[array.local].mutable {
            return Err("dynamic source destination not mutable".into());
        }
        let a = dynamic_region(f, off, array, index, vec![], check)?;
        return Ok(Some((a, false, None)));
    }
    let mut e = value;
    let mut suffix = vec![];
    while let ExprKind::Field(base, i) = &e.kind {
        let Ty::Record { fields, .. } = &base.ty else {
            return Err("dynamic suffix nominal type".into());
        };
        if fields.get(*i).is_none_or(|(_, t)| *t != e.ty) {
            return Err("dynamic suffix field type differs".into());
        }
        suffix.push(*i);
        e = base;
    }
    let ExprKind::Index(base, index) = &e.kind else {
        return Ok(None);
    };
    if !matches!(index.kind, ExprKind::Local(_)) {
        return Ok(None);
    }
    suffix.reverse();
    let array = projection(f, off, base, &mut None, &mut vec![])?;
    let Ty::Array(elem, _) = &array.ty else {
        return Err("dynamic index base type".into());
    };
    if **elem != e.ty {
        return Err("dynamic original selected nominal element differs".into());
    }
    let a = dynamic_region(f, off, array, index, suffix, check)?;
    let (dest, bound) = place(
        f,
        off,
        dst.ok_or("dynamic read requires materialized destination")?,
        &mut None,
    )?;
    if bound.is_some() || dest.ty != a.ty {
        return Err("dynamic read destination nominal type differs".into());
    }
    Ok(Some((a, true, Some(dest))))
}
fn witness(
    p: &VerifiedProgram,
    e: &DynamicEmission,
) -> Result<(CopyMachinePlan, Vec<Site>, Vec<CopyDynamicStage>), String> {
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
    let mut static_id = 0;
    let mut dynamic_id = 0;
    let mut dispatches = vec![];
    let mut dynamic_bounds = BTreeMap::new();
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
                        dst_place: Option<&Place>,
                        check: &mut Check<'_>|
         -> Result<(), String> {
            if let Some((access, read, destination)) =
                dynamic_access(f, &off, expr, dst_place, check)?
            {
                let st = e
                    .dynamic_stages
                    .get(dynamic_id)
                    .ok_or("dynamic Copy missing original stage")?;
                let n = words(&expr.ty)?;
                max_stage = max_stage.max(n);
                if st.site != which
                    || st.access != access
                    || st.direction
                        != if read {
                            DynamicDirection::Read
                        } else {
                            DynamicDirection::Write
                        }
                    || st.stage_first != total
                    || st.stage_words != n
                    || st.static_destination != destination
                    || access.ty != expr.ty
                {
                    return Err("dynamic Copy exact source access metadata differs".into());
                }
                let mut expected = Expected::default();
                if !read {
                    discover(f, &off, expr, &mut None, 0, &mut expected)?;
                    max_scratch = max_scratch.max(expected.scratch);
                }
                if st.rhs_bounds != expected.bounds
                    || st.len_roots != expected.len_roots
                    || st.fills.len() != expected.fills.len()
                {
                    return Err("dynamic Copy original RHS differs".into());
                }
                for (a, x) in st.fills.iter().zip(&expected.fills) {
                    if a.to != x.to || a.word_count != x.words || a.kind != x.kind {
                        return Err("dynamic Copy source RHS fill differs".into());
                    }
                }
                for b in expected.bounds {
                    if bounds
                        .insert((b.block, b.statement), (b, st.rhs_start, st.rhs_end))
                        .is_some()
                    {
                        return Err("dynamic Copy duplicate fixed RHS bound".into());
                    }
                }
                for (s, g) in expected.guards {
                    if guards.insert((s.block, s.statement), (s, g)).is_some() {
                        return Err("dynamic Copy duplicate scalar RHS check".into());
                    }
                }
                let d = &st.dispatch;
                if dynamic_bounds
                    .insert(
                        (access.guard.block, access.guard.statement),
                        (access.guard, d.guard_start, d.end),
                    )
                    .is_some()
                {
                    return Err("dynamic Copy duplicate Bounds identity".into());
                }
                if read {
                    if st.rhs_start != d.guard_start
                        || st.rhs_end != d.end
                        || st.commit_start != d.end
                    {
                        return Err("dynamic Copy read snapshot/commit differs".into());
                    }
                } else if st.rhs_end != d.guard_start
                    || st.commit_start != d.guard_start
                    || st.commit_end != d.end
                {
                    return Err("dynamic Copy write RHS before dispatch differs".into());
                }
                if d.arms.len() != access.arms.len() {
                    return Err("dynamic Copy missing arm metadata".into());
                }
                let mut arms = vec![];
                for (i, (a, x)) in d.arms.iter().zip(&access.arms).enumerate() {
                    if a.index != i || a.first_word != x.first_word || a.word_count != x.word_count
                    {
                        return Err("dynamic Copy arm nominal lane geometry differs".into());
                    }
                    arms.push(CopyDynamicArm {
                        index: i,
                        first_word: x.first_word,
                        condition_start: a.condition_start,
                        copy_start: a.copy_start,
                        copy_end: a.copy_end,
                        branch_end: a.branch_end,
                    });
                }
                stages.push(CopyMachineStage {
                    id: next,
                    start: st.rhs_start,
                    end: st.rhs_end,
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
                dispatches.push(CopyDynamicStage {
                    id: next,
                    index_word: access.index_word,
                    signed: f.locals[access.index_local].ty == Ty::I64,
                    read,
                    guard_start: d.guard_start,
                    guard_end: d.guard_end,
                    end: d.end,
                    arms,
                });
                sites.push(Site {
                    source: site(which),
                    ty: expr.ty.clone(),
                    index: Some(access.index_local),
                });
                next += 1;
                dynamic_id += 1;
                return Ok(());
            }
            let (destination, dst_bound) = if let Some(dst) = dst_place {
                let (d, b) = place(f, &off, dst, check)?;
                (Some(d), b)
            } else {
                (None, None)
            };
            let st = e
                .static_stages
                .get(static_id)
                .ok_or("Copy missing original stage")?;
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
            sites.push(Site {
                source: site(which),
                ty: expr.ty.clone(),
                index: None,
            });
            static_id += 1;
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
                    bind(
                        StageSite::Assign { block, statement },
                        value,
                        Some(dst),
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
                bind(StageSite::Branch { block }, condition, None, &mut adjacent)?;
                CopyMachineTail::Branch(*then_block, *else_block)
            }
            Terminator::Return(expr) => {
                bind(StageSite::Return { block }, expr, None, &mut adjacent)?;
                CopyMachineTail::Return
            }
            _ => return Err("Copy unsupported live terminator".into()),
        };
        machine_blocks.push(CopyMachineBlock { stages, tail });
    }
    if static_id != e.static_stages.len()
        || dynamic_id != e.dynamic_stages.len()
        || dynamic_id == 0
        || max_stage != e.stage_words
        || max_scratch != e.scalar_words
    {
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
            if g.machine_guard {
                if dynamic_bounds.remove(&key) != Some((g.site, g.start, g.end)) {
                    return Err("dynamic full original Bounds region differs".into());
                }
            } else if bounds.remove(&key) != Some((g.site, g.start, g.end)) {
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
    if !bounds.is_empty() || !guards.is_empty() || !dynamic_bounds.is_empty() {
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
        dispatches,
    ))
}

pub(in super::super) fn observe_emission(
    p: &VerifiedProgram,
    bytes: &[u8],
    e: &DynamicEmission,
) -> Result<CopyMachineObservation, String> {
    if bytes.get(193..) != Some(e.core.bytes.as_slice()) {
        return Err("dynamic Copy retained bytes differ".into());
    }
    let (plan, sites, dynamic) = witness(p, e)?;
    let (value, source) = execute_closed_o0_copy(p.program(), FUEL)?;
    let original = execute(p.program(), "main", &[], FUEL);
    if original != Outcome::Returned(value) {
        return Err("dynamic Copy independent source return differs".into());
    }
    let actual = model_closed_o0_dynamic_copy_elf(bytes, FUEL, &plan, &dynamic)?;
    let f = &p.program().functions[0];
    let mut machine = actual.events.iter();
    for s in source {
        match s {
            CopySourceEvent::Enter(b) => {
                if machine.next() != Some(&CopyMachineEvent::Enter(b)) {
                    return Err("dynamic Copy actual source block differs".into());
                }
            }
            CopySourceEvent::Stage {
                site: s,
                before: pre,
                rhs: v,
                after: post,
            } => {
                let mut event = machine.next().ok_or("dynamic Copy actual missing stage")?;
                let chosen = if let CopyMachineEvent::Selected { id, index } = event {
                    let v = Some((*id, *index));
                    event = machine
                        .next()
                        .ok_or("dynamic Copy actual missing selected stage")?;
                    v
                } else {
                    None
                };
                let CopyMachineEvent::Stage {
                    id,
                    before,
                    rhs,
                    after,
                } = event
                else {
                    return Err("dynamic Copy actual stage order differs".into());
                };
                let st = sites
                    .get(*id)
                    .ok_or("dynamic Copy actual source site absent")?;
                let expected_choice = if let Some(local) = st.index {
                    let n = match pre.get(local).and_then(Option::as_ref) {
                        Some(Value::I64(n)) => {
                            usize::try_from(*n).map_err(|_| "dynamic source signed index")?
                        }
                        Some(Value::U64(n)) => {
                            usize::try_from(*n).map_err(|_| "dynamic source unsigned index")?
                        }
                        _ => {
                            return Err(
                                "dynamic Copy source index sort/initialization differs".into()
                            );
                        }
                    };
                    Some((*id, n))
                } else {
                    None
                };
                let mut expected = vec![];
                flatten(&v, &st.ty, &mut expected)?;
                if chosen != expected_choice
                    || st.source != s
                    || *before != flatten_frame(f, &pre)?
                    || *rhs != expected
                    || *after != flatten_frame(f, &post)?
                {
                    return Err(
                        "dynamic Copy actual selected original arm/RHS/commit/peer trace differs"
                            .into(),
                    );
                }
            }
        }
    }
    if machine.next().is_some() {
        return Err("dynamic Copy extra actual stage event".into());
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
        return Err("dynamic Copy full independent return differs".into());
    }
    Ok(actual)
}

#[cfg(test)]
pub(in super::super) fn validate_emission(
    p: &VerifiedProgram,
    bytes: &[u8],
    emission: &DynamicEmission,
) -> Result<rable_semantics::ElfObservation, String> {
    Ok(observe_emission(p, bytes, emission)?.elf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::{Text, copy_emit::dynamic::emit_dynamic_copy, image};
    use std::{fs, os::unix::fs::PermissionsExt};
    fn proof(src: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(src).unwrap();
        let m = rable_mir::lower(&ast).unwrap();
        let r = rable_logic::verify(&m);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    const ARRAY: &str = "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}";
    const RECORD: &str = "struct Cell{x:u16,valid:bool} struct State{cells:[Cell;2],tag:u8} #[verified] #[total] fn main()->u16 ensures{result==42}{let mut s:State=new State{cells:[new Cell{x:7,valid:false},new Cell{x:42,valid:true}],tag:1};let i:i64=0;let j:i64=1;s.cells[i]=s.cells[j];return s.cells[i].x;}";
    const SAME: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{let a:[u64;3]=[7,7,9];let i:u64=1;let x:u64=a[i];return 42;}";
    const EMPTY: &str = "struct Cell{x:u16,empty:[u8;0]} #[verified] #[total] fn main()->u64 ensures{result==0}{let a:[Cell;2]=[new Cell{x:7,empty:[]},new Cell{x:42,empty:[]}];let i:u64=1;let cell:Cell=a[i];let z:[u8;0]=cell.empty;return z.len();}";
    const SIGNED: &str = "#[verified] #[total] fn main()->i16 ensures{result==-32768}{let a:[i16;2]=[7,-32768];let i:i64=1;return a[i];}";
    #[test]
    fn actual_dynamic_copy_full_original_selected_lane_trace_and_old_backend() {
        for (src, want) in [
            (ARRAY, 42),
            (RECORD, 42),
            (SAME, 42),
            (SIGNED, i16::MIN as u64),
            (EMPTY, 0),
        ] {
            let p = proof(src);
            let e = emit_dynamic_copy(&p).unwrap();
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
            let old = model_linux_elf(&fs::read(path).unwrap(), FUEL).unwrap();
            assert_eq!(old.exit_arg, want);
        }
    }
    #[test]
    fn same_result_wrong_dynamic_arm_and_upper_guard_rejected() {
        let p = proof(SAME);
        let mut e = emit_dynamic_copy(&p).unwrap();
        let d = &e.dynamic_stages[0].dispatch;
        // The actually selected lane is 1, but lane 0 has identical data.
        let at = d.arms[1].copy_start + 3;
        let old = e.core.bytes[at..at + 4].to_vec();
        let offset = i32::from_le_bytes(old.try_into().unwrap()) + 8;
        e.core.bytes[at..at + 4].copy_from_slice(&offset.to_le_bytes());
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 42);
        assert!(
            validate_emission(&p, &bytes, &e)
                .unwrap_err()
                .contains("lane access")
        );
        let mut e = emit_dynamic_copy(&p).unwrap();
        let d = &e.dynamic_stages[0].dispatch;
        // Enlarge only the full upper bound constant: selected input still
        // takes the same arm, but its actual guard is no longer exact.
        let at = d.guard_start + 7 + 2;
        e.core.bytes[at] = 4;
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 42);
        assert!(
            validate_emission(&p, &bytes, &e)
                .unwrap_err()
                .contains("upper guard")
        );
        let mut e = emit_dynamic_copy(&p).unwrap();
        let d = &e.dynamic_stages[0].dispatch;
        // Arm 0 falsely matches original index 1. Both values are seven,
        // hence scalar-only or payload-only checking cannot distinguish.
        let at = d.arms[0].condition_start + 2;
        e.core.bytes[at] = 1;
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 42);
        assert!(
            validate_emission(&p, &bytes, &e)
                .unwrap_err()
                .contains("equality arm")
        );
        let mut e = emit_dynamic_copy(&p).unwrap();
        let at = e.dynamic_stages[0].dispatch.guard_start + 7 + 2 + 4;
        e.core.bytes[at] = 1; // huge upper bound, unchanged low 32 bits
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(model_linux_elf(&bytes, FUEL).unwrap().exit_arg, 42);
        assert!(
            validate_emission(&p, &bytes, &e)
                .unwrap_err()
                .contains("upper guard")
        );
        let mut e = emit_dynamic_copy(&p).unwrap();
        e.dynamic_stages[0].access.index_local += 1;
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert!(validate_emission(&p, &bytes, &e).is_err());
        let p = proof(SIGNED);
        let mut e = emit_dynamic_copy(&p).unwrap();
        let at = e.dynamic_stages[0].dispatch.guard_start + 7 + 10 + 3;
        e.core.bytes[at + 1] = 0x82;
        let bytes = image(&Text::new(e.core.bytes.clone(), 0).unwrap()).unwrap();
        assert_eq!(
            model_linux_elf(&bytes, FUEL).unwrap().exit_arg,
            i16::MIN as u64
        );
        assert!(
            validate_emission(&p, &bytes, &e)
                .unwrap_err()
                .contains("signed nonnegative")
        );
    }
}

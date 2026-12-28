//! Private proof-bound dynamic Copy emission. Full index guards and a
//! finite set of constant nominal arms, never a raw machine pointer.
//! The fixed Copy and existing scalar routes remain separately admitted.

use super::super::asm::{DispatchSite, IndexSign, IndexedProjection, StackSlot};
use super::super::copy_lower::dynamic::{
    DynamicAccess, DynamicPlan, DynamicStep, plan_dynamic_copy,
};
use super::*;
use rable_mir::{ExprKind, Statement};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum DynamicDirection {
    Read,
    Write,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct AccessWitness {
    pub(in super::super) array: RegionWitness,
    pub(in super::super) index_local: usize,
    pub(in super::super) index_word: usize,
    pub(in super::super) index_kind: WordKind,
    pub(in super::super) guard: GuardSite,
    pub(in super::super) length: usize,
    pub(in super::super) stride: usize,
    pub(in super::super) suffix: Vec<usize>,
    pub(in super::super) ty: Ty,
    pub(in super::super) arms: Vec<RegionWitness>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct DynamicStageEmission {
    pub(in super::super) site: StageSite,
    pub(in super::super) direction: DynamicDirection,
    pub(in super::super) access: AccessWitness,
    pub(in super::super) stage_first: usize,
    pub(in super::super) stage_words: usize,
    /// For read, the dynamic dispatch itself fills the stage. For write,
    /// these are the entirely completed ordinary RHS fills before dispatch.
    pub(in super::super) rhs_start: usize,
    pub(in super::super) rhs_end: usize,
    pub(in super::super) fills: Vec<FillEmission>,
    pub(in super::super) rhs_bounds: Vec<GuardSite>,
    pub(in super::super) len_roots: Vec<usize>,
    pub(in super::super) dispatch: DispatchSite,
    /// A read snapshots one selected arm then commits to this static
    /// region. Write commits inside the selected arm of its dispatch.
    pub(in super::super) static_destination: Option<RegionWitness>,
    pub(in super::super) commit_start: usize,
    pub(in super::super) commit_end: usize,
}

#[derive(Debug)]
pub(in super::super) struct DynamicEmission {
    pub(in super::super) core: WidthEmission,
    pub(in super::super) local_words: usize,
    pub(in super::super) stage_words: usize,
    pub(in super::super) scalar_words: usize,
    pub(in super::super) static_stages: Vec<StageEmission>,
    pub(in super::super) dynamic_stages: Vec<DynamicStageEmission>,
}

struct CheckedAccess {
    projection: IndexedProjection,
    index: StackSlot,
    sign: IndexSign,
    witness: AccessWitness,
}

/// Rebind again from original frame and exact projection identities before
/// handing only checked constant geometry to the machine encoder.
fn checked_access(
    plan: &DynamicPlan<'_>,
    access: &DynamicAccess<'_>,
) -> Result<CheckedAccess, String> {
    let source = plan.frame.source();
    let statement = source
        .blocks
        .get(access.guard.block)
        .and_then(|b| b.statements.get(access.guard.statement))
        .ok_or_else(|| error("dynamic Bounds statement absent"))?;
    let Statement::Check {
        id,
        kind,
        predicate,
        ..
    } = statement
    else {
        return Err(error("dynamic Bounds identity not source check"));
    };
    if *id != access.guard.id
        || *kind != CheckKind::Bounds
        || !std::ptr::eq(predicate, access.predicate)
        || !plan.proof.check_proved("main", *id)
        || !matches!(access.index.kind,ExprKind::Local(id) if id==access.index_local)
    {
        return Err(error(
            "dynamic access lost exact source Bounds or index local",
        ));
    }

    let (array, array_witness) = source_region(&plan.frame, &access.array)?;
    let Ty::Array(_, declared_len) = access.array.shape.ty() else {
        return Err(error("dynamic access base not exact array"));
    };
    if *declared_len != access.length
        || access.arms.len() != access.length
        || access.arms.is_empty()
    {
        return Err(error("dynamic extent differs from original array"));
    }
    let stride = access.array.shape.element(0)?.shape.word_count();
    if stride != access.stride {
        return Err(error(
            "dynamic stride differs from original nominal element",
        ));
    }
    let offset = access.arms[0]
        .first_word
        .checked_sub(access.array.first_word)
        .ok_or_else(|| error("dynamic arm precedes array region"))?;
    let projection = array
        .indexed_projection(
            access.length,
            access.stride,
            offset,
            access.shape.word_count(),
        )
        .map_err(asm)?;
    let mut arms = Vec::new();
    for (i, arm) in access.arms.iter().enumerate() {
        let (actual, witness) = source_region(&plan.frame, arm)?;
        let mut path = access.array.path.clone();
        path.push(ProjectionStep::Element(i));
        path.extend(access.suffix.iter().copied().map(ProjectionStep::Field));
        if arm.local != access.array.local
            || arm.path != path
            || arm.shape.ty() != access.shape.ty()
            || arm.shape.lanes() != access.shape.lanes()
            || actual != projection.arm(i).map_err(asm)?
        {
            return Err(error("dynamic arm not exact original nominal slot region"));
        }
        arms.push(witness);
    }
    let index = plan.frame.local(access.index_local)?;
    if index.shape().ty() != &access.index.ty
        || index.shape().word_count() != 1
        || WordKind::from_ty(index.shape().ty()).ok() != Some(access.index_kind)
    {
        return Err(error("dynamic index not exact canonical scalar local"));
    }
    let sign = match index.shape().ty() {
        Ty::I64 => IndexSign::Signed,
        Ty::U64 => IndexSign::Unsigned,
        _ => return Err(error("dynamic index is not I64/U64")),
    };
    Ok(CheckedAccess {
        projection,
        index: index.word(0)?,
        sign,
        witness: AccessWitness {
            array: array_witness,
            index_local: access.index_local,
            index_word: index.first_word(),
            index_kind: access.index_kind,
            guard: access.guard,
            length: access.length,
            stride: access.stride,
            suffix: access.suffix.clone(),
            ty: access.shape.ty().clone(),
            arms,
        },
    })
}

fn read_stage(
    emitter: &mut CopyEmitter<'_, '_>,
    plan: &DynamicPlan<'_>,
    site: StageSite,
    destination: &Region<'_>,
    access: &DynamicAccess<'_>,
    mut adjacent: Option<GuardSite>,
) -> Result<DynamicStageEmission, String> {
    let checked = checked_access(plan, access)?;
    let stage = emitter
        .staging
        .subregion(0, access.shape.word_count())
        .map_err(asm)?;
    let (target, witness) = source_region(&plan.frame, destination)?;
    if destination.shape.ty() != access.shape.ty()
        || destination.shape.lanes() != access.shape.lanes()
    {
        return Err(error("dynamic read changes destination nominal type"));
    }
    let start = emitter
        .scalar
        .guard(access.guard, CheckKind::Bounds, &mut adjacent)?;
    let trap = emitter.scalar.guard_trap_label()?;
    let dispatch = emitter
        .scalar
        .assembler()
        .copy_indexed_to_stage(stage, checked.projection, checked.index, checked.sign, trap)
        .map_err(asm)?;
    if dispatch.guard_start != start {
        return Err(error(
            "dynamic read guard offset differs from source-bound emission",
        ));
    }
    emitter.scalar.record_guard(access.guard, start, true);
    let commit_start = emitter.scalar.position();
    emitter
        .scalar
        .assembler()
        .copy_words(target, stage)
        .map_err(asm)?;
    let commit_end = emitter.scalar.position();
    Ok(DynamicStageEmission {
        site,
        direction: DynamicDirection::Read,
        access: checked.witness,
        stage_first: stage.first_word(),
        stage_words: stage.word_count(),
        rhs_start: start,
        rhs_end: dispatch.end,
        fills: vec![],
        rhs_bounds: vec![],
        len_roots: vec![],
        dispatch,
        static_destination: Some(witness),
        commit_start,
        commit_end,
    })
}

fn write_stage(
    emitter: &mut CopyEmitter<'_, '_>,
    plan: &DynamicPlan<'_>,
    site: StageSite,
    access: &DynamicAccess<'_>,
    value: &Stage<'_>,
    mut adjacent: Option<GuardSite>,
) -> Result<DynamicStageEmission, String> {
    let checked = checked_access(plan, access)?;
    if value.shape.ty() != access.shape.ty() || value.shape.lanes() != access.shape.lanes() {
        return Err(error("dynamic write changes destination nominal type"));
    }
    // Complete ordinary RHS stage before loading the destination's dynamic
    // index. Source plan distinguishes the exact destination Bounds proof
    // from all RHS expressions; it cannot authorize another operation.
    let PreparedStage {
        region: stage,
        start: rhs_start,
        end: rhs_end,
        fills,
    } = emitter.fill_stage(value, &mut None)?;
    let start = emitter
        .scalar
        .guard(access.guard, CheckKind::Bounds, &mut adjacent)?;
    let trap = emitter.scalar.guard_trap_label()?;
    let dispatch = emitter
        .scalar
        .assembler()
        .copy_stage_to_indexed(checked.projection, checked.index, checked.sign, stage, trap)
        .map_err(asm)?;
    if dispatch.guard_start != start || start != rhs_end {
        return Err(error(
            "dynamic destination selection preceded complete RHS stage",
        ));
    }
    emitter.scalar.record_guard(access.guard, start, true);
    let commit_end = emitter.scalar.position();
    Ok(DynamicStageEmission {
        site,
        direction: DynamicDirection::Write,
        access: checked.witness,
        stage_first: stage.first_word(),
        stage_words: stage.word_count(),
        rhs_start,
        rhs_end,
        fills,
        rhs_bounds: value.bounds.clone(),
        len_roots: value.len_roots.clone(),
        dispatch,
        static_destination: None,
        commit_start: start,
        commit_end,
    })
}

/// Dynamic fixed-array route remains a raw private data candidate. No
/// executable or host execution is returned here.
pub(in super::super) fn emit_dynamic_copy(
    proof: &VerifiedProgram,
) -> Result<DynamicEmission, String> {
    let plan = plan_dynamic_copy(proof)?;
    if !std::ptr::eq(plan.proof, proof) {
        return Err(error("dynamic Copy plan lost exact proof token"));
    }
    let frame = plan.frame.layout();
    let local_words = plan.frame.local_words();
    if local_words
        .checked_add(plan.stage_words)
        .and_then(|n| n.checked_add(plan.scalar_words))
        != Some(frame.slot_count())
    {
        return Err(error("dynamic local, stage and scalar banks differ"));
    }
    let mut emitter = CopyEmitter {
        scalar: Emitter::for_copy_frame(proof, &plan.frame, plan.stage_words, plan.scalar_words)?,
        frame: &plan.frame,
        staging: frame.region(local_words, plan.stage_words).map_err(asm)?,
        stages: Vec::new(),
    };
    let mut labels = Vec::new();
    for _ in &plan.blocks {
        labels.push(emitter.scalar.assembler().new_label().map_err(asm)?);
    }
    let label = |i: usize| {
        labels
            .get(i)
            .copied()
            .ok_or_else(|| error("dynamic source block outside plan"))
    };
    emitter.scalar.assembler().prologue(frame).map_err(asm)?;
    emitter
        .scalar
        .assembler()
        .jmp(label(plan.entry)?)
        .map_err(asm)?;
    let mut block_offsets = Vec::new();
    let mut dynamic_stages = Vec::new();
    for (block_id, block) in plan.blocks.iter().enumerate() {
        emitter
            .scalar
            .assembler()
            .bind(label(block_id)?)
            .map_err(asm)?;
        block_offsets.push(emitter.scalar.position());
        let mut adjacent = None;
        for (index, step) in block.steps.iter().enumerate() {
            let site = StageSite::Assign {
                block: block_id,
                statement: index,
            };
            match step {
                DynamicStep::Static(CopyStep::Check(check)) => {
                    if check.block != block_id || check.statement != index {
                        return Err(error("dynamic source check coordinates differ"));
                    }
                    emitter.scalar.check_site(*check)?;
                    adjacent = Some(*check);
                }
                DynamicStep::Static(CopyStep::Assign {
                    destination,
                    value,
                    destination_bound,
                }) => {
                    emitter.stage(
                        site,
                        value,
                        Some(destination),
                        *destination_bound,
                        adjacent.take(),
                    )?;
                }
                DynamicStep::Read {
                    destination,
                    access,
                } => {
                    dynamic_stages.push(read_stage(
                        &mut emitter,
                        &plan,
                        site,
                        destination,
                        access,
                        adjacent.take(),
                    )?);
                }
                DynamicStep::Write { destination, value } => {
                    dynamic_stages.push(write_stage(
                        &mut emitter,
                        &plan,
                        site,
                        destination,
                        value,
                        adjacent.take(),
                    )?);
                }
            }
        }
        match &block.tail {
            CopyTail::Jump(to) => emitter.scalar.assembler().jmp(label(*to)?).map_err(asm)?,
            CopyTail::Branch { condition, yes, no } => {
                if condition.shape.ty() != &Ty::Bool {
                    return Err(error("dynamic source branch not Bool"));
                }
                emitter.stage(
                    StageSite::Branch { block: block_id },
                    condition,
                    None,
                    None,
                    adjacent.take(),
                )?;
                emitter.scalar.assembler().test(Rax, Rax).map_err(asm)?;
                emitter
                    .scalar
                    .assembler()
                    .jcc(Condition::Ne, label(*yes)?)
                    .map_err(asm)?;
                emitter.scalar.assembler().jmp(label(*no)?).map_err(asm)?;
            }
            CopyTail::Return(value) => {
                if WordKind::from_ty(value.shape.ty()).ok() != Some(plan.frame.result()) {
                    return Err(error("dynamic return differs from scalar source"));
                }
                emitter.stage(
                    StageSite::Return { block: block_id },
                    value,
                    None,
                    None,
                    adjacent.take(),
                )?;
                emitter.scalar.assembler().epilogue().map_err(asm)?;
            }
            CopyTail::Trap => {
                if !proof.block_unreachable("main", block_id) {
                    return Err(error("dynamic source trap not proved dead"));
                }
                emitter.scalar.assembler().trap().map_err(asm)?;
            }
        }
    }
    let core = emitter.scalar.finish(block_offsets, plan.frame.result())?;
    Ok(DynamicEmission {
        core,
        local_words,
        stage_words: plan.stage_words,
        scalar_words: plan.scalar_words,
        static_stages: emitter.stages,
        dynamic_stages,
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::word_width::Signedness;
    use super::super::emit_copy;
    use super::*;

    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let ast = rable_syntax::parse(source).map_err(|why| format!("{why:?}"))?;
        let mir = rable_mir::lower(&ast).map_err(|why| format!("{why:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof unavailable".into())
    }

    fn lane_bytes(load: bool, word: usize) -> Vec<u8> {
        let opcode = if load { 0x8b } else { 0x89 };
        let mut bytes = vec![0x48, opcode, 0x85];
        bytes.extend_from_slice(&(-8 * (word as i32 + 1)).to_le_bytes());
        bytes
    }
    fn copy_bytes(dst: usize, src: usize, count: usize) -> Vec<u8> {
        let mut bytes = vec![];
        for i in 0..count {
            bytes.extend(lane_bytes(true, src + i));
            bytes.extend(lane_bytes(false, dst + i));
        }
        bytes
    }
    fn rel_target(bytes: &[u8], offset: usize, opcode: &[u8]) -> usize {
        assert_eq!(&bytes[offset..offset + opcode.len()], opcode);
        let at = offset + opcode.len();
        let displacement = i32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        usize::try_from((at + 4) as i64 + i64::from(displacement)).unwrap()
    }

    fn audit(proof: &VerifiedProgram, output: &DynamicEmission) {
        let core = &output.core;
        let trap = core.trap_offset.unwrap();
        assert_eq!(&core.bytes[trap..trap + 2], &[0x0f, 0x0b]);
        let total = output.local_words + output.stage_words + output.scalar_words;
        assert_eq!(core.frame_bytes as usize, (total * 8 + 15) & !15);
        assert_eq!(
            core.block_offsets.len(),
            proof.program().functions[0].blocks.len()
        );
        assert!(core.block_offsets.windows(2).all(|p| p[0] < p[1]));
        assert!(!output.static_stages.is_empty());
        for static_stage in &output.static_stages {
            assert_eq!(static_stage.first_word, output.local_words);
            assert!(static_stage.commit_end <= core.bytes.len());
        }
        for stage in &output.dynamic_stages {
            let access = &stage.access;
            let dispatch = &stage.dispatch;
            assert_eq!(stage.stage_first, output.local_words);
            assert!(stage.stage_words <= output.stage_words);
            assert_eq!(access.array.word_count, access.length * access.stride);
            assert_eq!(access.arms.len(), access.length);
            assert_eq!(dispatch.arms.len(), access.length);
            assert_eq!(access.guard.kind, CheckKind::Bounds);
            assert!(proof.check_proved("main", access.guard.id));
            assert!(core.guards.iter().any(|g| g.site == access.guard
                && g.machine_guard
                && g.start == dispatch.guard_start
                && g.end == dispatch.end));
            let signed = matches!(
                access.index_kind,
                WordKind::Integer {
                    sign: Signedness::Signed,
                    ..
                }
            );
            let guard = &core.bytes[dispatch.guard_start..dispatch.guard_end];
            // Independent full RCX frame load + comparison encodings.
            let mut load = vec![0x48, 0x8b, 0x8d];
            load.extend_from_slice(&(-8 * (access.index_word as i32 + 1)).to_le_bytes());
            assert_eq!(&guard[..7], load.as_slice());
            let mut upper = dispatch.guard_start + 7;
            if signed {
                assert_eq!(
                    &core.bytes[upper..upper + 13],
                    &[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x39, 0xc1]
                );
                assert_eq!(rel_target(&core.bytes, upper + 13, &[0x0f, 0x8c]), trap);
                upper += 19;
            }
            let mut bound = vec![0x48, 0xb8];
            bound.extend_from_slice(&(access.length as u64).to_le_bytes());
            bound.extend_from_slice(&[0x48, 0x39, 0xc1]);
            assert_eq!(&core.bytes[upper..upper + 13], bound.as_slice());
            assert_eq!(rel_target(&core.bytes, upper + 13, &[0x0f, 0x83]), trap);
            assert_eq!(upper + 19, dispatch.guard_end);
            for (i, (arm, emitted)) in access.arms.iter().zip(&dispatch.arms).enumerate() {
                assert_eq!(emitted.index, i);
                assert_eq!(arm.local, access.array.local);
                let mut path = access.array.path.clone();
                path.push(ProjectionStep::Element(i));
                path.extend(access.suffix.iter().copied().map(ProjectionStep::Field));
                assert_eq!(arm.path, path);
                assert_eq!(arm.ty, access.ty);
                assert_eq!(arm.first_word, emitted.first_word);
                assert_eq!(arm.word_count, emitted.word_count);
                let mut compare = vec![0x48, 0xb8];
                compare.extend_from_slice(&(i as u64).to_le_bytes());
                compare.extend_from_slice(&[0x48, 0x39, 0xc1]);
                let start = emitted.condition_start;
                assert_eq!(&core.bytes[start..start + 13], compare.as_slice());
                assert_eq!(
                    rel_target(&core.bytes, start + 13, &[0x0f, 0x85]),
                    emitted.branch_end
                );
                assert_eq!(emitted.copy_start, start + 19);
                let expected = match stage.direction {
                    DynamicDirection::Read => {
                        copy_bytes(stage.stage_first, arm.first_word, arm.word_count)
                    }
                    DynamicDirection::Write => {
                        copy_bytes(arm.first_word, stage.stage_first, arm.word_count)
                    }
                };
                assert_eq!(
                    &core.bytes[emitted.copy_start..emitted.copy_end],
                    expected.as_slice()
                );
                assert_eq!(
                    rel_target(&core.bytes, emitted.copy_end, &[0xe9]),
                    dispatch.end
                );
                assert_eq!(emitted.branch_end, emitted.copy_end + 5);
            }
            assert_eq!(rel_target(&core.bytes, dispatch.end - 5, &[0xe9]), trap);
            match stage.direction {
                DynamicDirection::Read => {
                    assert!(
                        stage.fills.is_empty()
                            && stage.rhs_bounds.is_empty()
                            && stage.len_roots.is_empty()
                    );
                    assert_eq!(stage.rhs_start, dispatch.guard_start);
                    assert_eq!(stage.rhs_end, dispatch.end);
                    assert_eq!(stage.commit_start, dispatch.end);
                    let dest = stage.static_destination.as_ref().unwrap();
                    assert_eq!(
                        &core.bytes[stage.commit_start..stage.commit_end],
                        copy_bytes(dest.first_word, stage.stage_first, stage.stage_words)
                    );
                }
                DynamicDirection::Write => {
                    assert!(stage.static_destination.is_none());
                    assert!(stage.rhs_start <= stage.rhs_end);
                    assert_eq!(stage.rhs_end, dispatch.guard_start);
                    assert_eq!(stage.commit_start, dispatch.guard_start);
                    assert_eq!(stage.commit_end, dispatch.end);
                    assert_eq!(
                        stage
                            .fills
                            .iter()
                            .map(|fill| fill.word_count)
                            .sum::<usize>(),
                        stage.stage_words
                    );
                    assert!(stage.fills.iter().all(|fill| fill.end <= stage.rhs_end));
                }
            }
        }
    }

    #[test]
    fn exact_dynamic_same_root_read_write_is_snapshotted_before_selection() {
        let proof=verify("#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}").unwrap();
        assert!(emit_copy(&proof).is_err());
        let output = emit_dynamic_copy(&proof).unwrap();
        audit(&proof, &output);
        assert_eq!(
            output
                .dynamic_stages
                .iter()
                .map(|stage| stage.direction)
                .collect::<Vec<_>>(),
            [
                DynamicDirection::Read,
                DynamicDirection::Write,
                DynamicDirection::Read
            ]
        );
        assert!(
            output
                .dynamic_stages
                .iter()
                .all(|stage| stage.access.length == 3 && stage.access.stride == 1)
        );
    }

    #[test]
    fn signed_nested_record_array_preserves_nominal_stride_and_suffix() {
        let proof=verify("struct Cell{x:u16,valid:bool} struct State{cells:[Cell;2],tag:u8} #[verified] #[total] fn main()->u16 ensures{result==42}{let mut s:State=new State{cells:[new Cell{x:7,valid:false},new Cell{x:42,valid:true}],tag:1};let i:i64=0;let j:i64=1;s.cells[i]=s.cells[j];return s.cells[i].x;}").unwrap();
        let output = emit_dynamic_copy(&proof).unwrap();
        audit(&proof, &output);
        assert!(
            output
                .dynamic_stages
                .iter()
                .all(|stage| stage.access.stride == 2
                    && stage.access.length == 2
                    && stage.access.array.path == [ProjectionStep::Field(0)])
        );
        // Ordinary MIR materializes the complete selected Cell before its
        // subsequent fixed .x projection; do not pretend a direct suffix
        // instruction exists when the retained source uses that snapshot.
        let last_read = output
            .dynamic_stages
            .iter()
            .rev()
            .find(|stage| stage.direction == DynamicDirection::Read)
            .unwrap();
        assert!(last_read.access.suffix.is_empty());
        assert_eq!(last_read.stage_words, 2);
        let materialized = last_read.static_destination.as_ref().unwrap();
        assert!(
            output
                .static_stages
                .iter()
                .flat_map(|stage| &stage.fills)
                .any(|fill| {
                    matches!(&fill.kind, FillKind::Copy(source)
                if source.local == materialized.local
                    && source.path == [ProjectionStep::Field(0)]
                    && source.first_word == materialized.first_word
                    && source.word_count == 1)
                })
        );
    }

    #[test]
    fn fixed_route_stays_separate_and_wrong_dynamic_guard_rejected() {
        let proof=verify("#[verified] #[total] fn main()->u8 ensures{result==42}{let a:[u8;2]=[7,42];return a[1];}").unwrap();
        assert!(emit_copy(&proof).is_ok());
        assert!(emit_dynamic_copy(&proof).is_err());
        let proof=verify("#[verified] #[total] fn main()->u8 ensures{result==42}{let a:[u8;2]=[7,42];let i:u64=1;return a[i];}").unwrap();
        let mut mir = proof.program().clone();
        let check = mir.functions[0]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.statements)
            .find(|s| {
                matches!(
                    s,
                    Statement::Check {
                        kind: CheckKind::Bounds,
                        ..
                    }
                )
            })
            .unwrap();
        let Statement::Check { kind, .. } = check else {
            unreachable!()
        };
        *kind = CheckKind::Assertion;
        if let Some(reproved) = rable_logic::verify(&mir).verified {
            assert!(emit_dynamic_copy(&reproved).is_err());
        }
        assert!(emit_dynamic_copy(&proof).is_ok());
    }
}

//! Private fixed Copy aggregate emission from the exact retained source
//! proof. No public admission, host execution, packed storage, raw pointers,
//! or caller-supplied plan. A completed disjoint RHS stage is always
//! committed before any destination appears changed.

use super::asm::{AsmError, Condition, FrameRegion, Register};
use super::copy_abi::CopyFrame;
use super::copy_lower::{CopyStep, CopyTail, Fill, ProjectionStep, Region, Stage, plan_copy};
use super::width_emit::{Emitter, WidthEmission};
use super::width_lower::{Action, GuardSite};
use super::word_width::WordKind;
use rable_logic::VerifiedProgram;
use rable_mir::{CheckKind, Ty};

use Register::Rax;

#[path = "copy_emit/dynamic.rs"]
pub(super) mod dynamic;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RegionWitness {
    pub(super) local: usize,
    pub(super) first_word: usize,
    pub(super) word_count: usize,
    pub(super) ty: Ty,
    pub(super) path: Vec<ProjectionStep>,
    pub(super) whole: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum StageSite {
    Assign { block: usize, statement: usize },
    Branch { block: usize },
    Return { block: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FillKind {
    Copy(RegionWitness),
    Immediate { kind: WordKind, bits: u64 },
    Scalar(WordKind),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct FillEmission {
    /// Offset in the complete staged value, not a byte offset.
    pub(super) to: usize,
    pub(super) word_count: usize,
    pub(super) kind: FillKind,
    pub(super) start: usize,
    pub(super) end: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct StageEmission {
    pub(super) site: StageSite,
    pub(super) ty: Ty,
    pub(super) first_word: usize,
    pub(super) word_count: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) fills: Vec<FillEmission>,
    pub(super) bounds: Vec<GuardSite>,
    pub(super) len_roots: Vec<usize>,
    /// None means one scalar stage lane is read into RAX for branch/return.
    pub(super) destination: Option<RegionWitness>,
    pub(super) destination_bound: Option<GuardSite>,
    pub(super) commit_start: usize,
    pub(super) commit_end: usize,
}

#[derive(Debug)]
pub(super) struct CopyEmission {
    pub(super) core: WidthEmission,
    pub(super) local_words: usize,
    pub(super) stage_words: usize,
    pub(super) scalar_words: usize,
    pub(super) stages: Vec<StageEmission>,
}

fn error(why: &str) -> String {
    format!("private fixed Copy O0 emission: {why}")
}
fn asm(why: AsmError) -> String {
    error(&why.to_string())
}

fn source_region(
    frame: &CopyFrame<'_>,
    region: &Region<'_>,
) -> Result<(FrameRegion, RegionWitness), String> {
    let mut actual = frame.local(region.local)?.clone();
    for &step in &region.path {
        actual = match step {
            ProjectionStep::Field(index) => actual.field(index)?,
            ProjectionStep::Element(index) => actual.element(index)?,
        };
    }
    if actual.first_word() != region.first_word
        || actual.shape().ty() != region.shape.ty()
        || actual.shape().lanes() != region.shape.lanes()
        || region.whole != region.path.is_empty()
        || region
            .first_word
            .checked_add(region.shape.word_count())
            .is_none_or(|end| end > frame.local_words())
    {
        return Err(error(
            "source region differs from original nominal projection",
        ));
    }
    let raw = frame
        .layout()
        .region(actual.first_word(), actual.word_count())
        .map_err(asm)?;
    Ok((
        raw,
        RegionWitness {
            local: region.local,
            first_word: region.first_word,
            word_count: region.shape.word_count(),
            ty: region.shape.ty().clone(),
            path: region.path.clone(),
            whole: region.whole,
        },
    ))
}

pub(super) fn mark_lanes(
    stage: &Stage<'_>,
    filled: &mut [bool],
    to: usize,
    kinds: &[WordKind],
) -> Result<(), String> {
    let end = to
        .checked_add(kinds.len())
        .ok_or_else(|| error("stage extent overflow"))?;
    if stage.shape.lanes().get(to..end) != Some(kinds) {
        return Err(error("stage leaf kind differs from nominal layout"));
    }
    for lane in filled
        .get_mut(to..end)
        .ok_or_else(|| error("stage coverage range absent"))?
    {
        if *lane {
            return Err(error("duplicate stage lane write"));
        }
        *lane = true;
    }
    Ok(())
}

pub(super) fn scalar_guard(ops: &[Action]) -> Result<Option<GuardSite>, String> {
    let mut guard = None;
    for op in ops {
        let site = match op {
            Action::Arithmetic { guard, .. }
            | Action::CheckedNeg { guard, .. }
            | Action::CheckedCast { guard, .. }
            | Action::Finite {
                shift_guard: Some(guard),
                ..
            } => Some(*guard),
            Action::Store { .. } => {
                return Err(error("aggregate RHS scalar action would mutate source"));
            }
            _ => None,
        };
        if let Some(site) = site
            && guard.replace(site).is_some()
        {
            return Err(error("multiple source guards in one scalar fill"));
        }
    }
    Ok(guard)
}

struct CopyEmitter<'a, 'p> {
    scalar: Emitter<'a, 'p>,
    frame: &'a CopyFrame<'p>,
    staging: FrameRegion,
    stages: Vec<StageEmission>,
}

struct PreparedStage {
    region: FrameRegion,
    start: usize,
    end: usize,
    fills: Vec<FillEmission>,
}

impl CopyEmitter<'_, '_> {
    fn fill_stage(
        &mut self,
        value: &Stage<'_>,
        adjacent: &mut Option<GuardSite>,
    ) -> Result<PreparedStage, String> {
        let stage = self
            .staging
            .subregion(0, value.shape.word_count())
            .map_err(asm)?;
        let mut filled = vec![false; stage.word_count()];
        let start = self.scalar.position();
        for &bound in &value.bounds {
            self.scalar.guard(bound, CheckKind::Bounds, adjacent)?;
        }
        let mut fills = Vec::new();
        for fill in &value.fills {
            let fill_start = self.scalar.position();
            let (to, words, kind) = match fill {
                Fill::Copy { to, from } => {
                    let (source, witness) = source_region(self.frame, from)?;
                    mark_lanes(value, &mut filled, *to, from.shape.lanes())?;
                    let target = stage.subregion(*to, witness.word_count).map_err(asm)?;
                    self.scalar
                        .assembler()
                        .copy_words(target, source)
                        .map_err(asm)?;
                    (*to, witness.word_count, FillKind::Copy(witness))
                }
                Fill::Immediate { to, kind, bits } => {
                    if !kind.canonical(*bits) {
                        return Err(error("immediate not full canonical lane"));
                    }
                    mark_lanes(value, &mut filled, *to, &[*kind])?;
                    let slot = stage.word(*to).map_err(asm)?;
                    self.scalar.assembler().mov_imm(Rax, *bits).map_err(asm)?;
                    self.scalar.assembler().store(slot, Rax).map_err(asm)?;
                    (
                        *to,
                        1,
                        FillKind::Immediate {
                            kind: *kind,
                            bits: *bits,
                        },
                    )
                }
                Fill::Scalar { to, kind, ops } => {
                    mark_lanes(value, &mut filled, *to, &[*kind])?;
                    let guard = scalar_guard(ops)?;
                    let supplied = if guard.is_some() {
                        let found = adjacent.take();
                        if found != guard {
                            return Err(error("scalar fill lost exact adjacent source guard"));
                        }
                        found
                    } else {
                        None
                    };
                    self.scalar.actions(ops, supplied)?;
                    let slot = stage.word(*to).map_err(asm)?;
                    self.scalar.assembler().store(slot, Rax).map_err(asm)?;
                    (*to, 1, FillKind::Scalar(*kind))
                }
            };
            fills.push(FillEmission {
                to,
                word_count: words,
                kind,
                start: fill_start,
                end: self.scalar.position(),
            });
        }
        if filled.iter().any(|written| !written) {
            return Err(error(
                "stage not fully initialized; no prezero substitution",
            ));
        }
        let end = self.scalar.position();
        for &bound in &value.bounds {
            // Constant projections are statically checked at planning and
            // independently rebound; no additional dynamic access emitted.
            self.scalar.record_guard(bound, start, false);
        }

        Ok(PreparedStage {
            region: stage,
            start,
            end,
            fills,
        })
    }

    fn stage(
        &mut self,
        site: StageSite,
        value: &Stage<'_>,
        destination: Option<&Region<'_>>,
        destination_bound: Option<GuardSite>,
        mut adjacent: Option<GuardSite>,
    ) -> Result<(), String> {
        // A static destination check introduces no runtime address.
        if let Some(bound) = destination_bound {
            self.scalar.guard(bound, CheckKind::Bounds, &mut adjacent)?;
        }
        let PreparedStage {
            region: stage,
            start,
            end,
            fills,
        } = self.fill_stage(value, &mut adjacent)?;
        let commit_start = self.scalar.position();
        let destination = if let Some(destination) = destination {
            let (target, witness) = source_region(self.frame, destination)?;
            if destination.shape.ty() != value.shape.ty()
                || destination.shape.lanes() != value.shape.lanes()
            {
                return Err(error("commit changes exact nominal Copy type"));
            }
            // Entire RHS staged first, even for an exact self-assignment.
            // Source locals are in the local bank; stage is disjoint.
            self.scalar
                .assembler()
                .copy_words(target, stage)
                .map_err(asm)?;
            Some(witness)
        } else {
            if stage.word_count() != 1 || WordKind::from_ty(value.shape.ty()).is_err() {
                return Err(error("branch/return not an exact scalar stage"));
            }
            self.scalar
                .assembler()
                .load(Rax, stage.word(0).map_err(asm)?)
                .map_err(asm)?;
            None
        };
        let commit_end = self.scalar.position();
        if let Some(bound) = destination_bound {
            self.scalar.record_guard(bound, commit_start, false);
        }
        self.stages.push(StageEmission {
            site,
            ty: value.shape.ty().clone(),
            first_word: stage.first_word(),
            word_count: stage.word_count(),
            start,
            end,
            fills,
            bounds: value.bounds.clone(),
            len_roots: value.len_roots.clone(),
            destination,
            destination_bound,
            commit_start,
            commit_end,
        });
        Ok(())
    }
}

/// Emit a closed fixed Copy main from the retained exact source proof only.
/// The result is raw machine text with source-bound metadata for a separate
/// independent observer. Never admits an executable or changes a route.
pub(super) fn emit_copy(proof: &VerifiedProgram) -> Result<CopyEmission, String> {
    let plan = plan_copy(proof)?;
    if !std::ptr::eq(proof, plan.proof) {
        return Err(error(
            "Copy plan no longer retains exact verification token",
        ));
    }
    let frame = plan.frame.layout();
    let local_words = plan.frame.local_words();
    if local_words
        .checked_add(plan.stage_words)
        .and_then(|n| n.checked_add(plan.scalar_words))
        != Some(frame.slot_count())
    {
        return Err(error("local, stage and scalar banks differ from frame"));
    }
    let staging = frame.region(local_words, plan.stage_words).map_err(asm)?;
    let mut emitter = CopyEmitter {
        scalar: Emitter::for_copy(&plan)?,
        frame: &plan.frame,
        staging,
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
            .ok_or_else(|| error("block outside source plan"))
    };
    emitter.scalar.assembler().prologue(frame).map_err(asm)?;
    emitter
        .scalar
        .assembler()
        .jmp(label(plan.entry)?)
        .map_err(asm)?;
    let mut block_offsets = Vec::new();
    for (block_id, block) in plan.blocks.iter().enumerate() {
        emitter
            .scalar
            .assembler()
            .bind(label(block_id)?)
            .map_err(asm)?;
        block_offsets.push(emitter.scalar.position());
        let mut adjacent = None;
        for (index, step) in block.steps.iter().enumerate() {
            match step {
                CopyStep::Check(site) => {
                    if site.block != block_id || site.statement != index {
                        return Err(error(
                            "proved source statement no longer matches Copy check",
                        ));
                    }
                    emitter.scalar.check_site(*site)?;
                    adjacent = Some(*site);
                }
                CopyStep::Assign {
                    destination,
                    value,
                    destination_bound,
                } => {
                    emitter.stage(
                        StageSite::Assign {
                            block: block_id,
                            statement: index,
                        },
                        value,
                        Some(destination),
                        *destination_bound,
                        adjacent.take(),
                    )?;
                }
            }
        }
        match &block.tail {
            CopyTail::Jump(to) => emitter.scalar.assembler().jmp(label(*to)?).map_err(asm)?,
            CopyTail::Branch { condition, yes, no } => {
                if condition.shape.ty() != &Ty::Bool {
                    return Err(error("non-Bool aggregate branch condition"));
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
                    return Err(error("Copy return type differs"));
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
                    return Err(error("unproved dead Copy source block"));
                }
                emitter.scalar.assembler().trap().map_err(asm)?;
            }
        }
    }
    let core = emitter.scalar.finish(block_offsets, plan.frame.result())?;
    Ok(CopyEmission {
        core,
        local_words,
        stage_words: plan.stage_words,
        scalar_words: plan.scalar_words,
        stages: emitter.stages,
    })
}

#[cfg(test)]
mod tests {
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
        // Independent expected descending RBP displacement for canonical lane.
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
    fn audit(proof: &VerifiedProgram, output: &CopyEmission) {
        let core = &output.core;
        let total = output.local_words + output.stage_words + output.scalar_words;
        assert_eq!(core.frame_bytes as usize, (total * 8 + 15) & !15);
        assert_eq!(
            core.block_offsets.len(),
            proof.program().functions[0].blocks.len()
        );
        assert!(core.block_offsets.windows(2).all(|p| p[0] < p[1]));
        assert!(
            core.block_offsets
                .iter()
                .all(|&offset| offset < core.bytes.len())
        );
        assert!(
            core.check_sites
                .iter()
                .all(|c| proof.check_proved("main", c.site.id))
        );
        if let Some(trap) = core.trap_offset {
            assert_eq!(&core.bytes[trap..trap + 2], &[0x0f, 0x0b]);
        }
        for stage in &output.stages {
            assert_eq!(stage.first_word, output.local_words);
            assert!(stage.word_count <= output.stage_words);
            assert_eq!(stage.end, stage.commit_start);
            assert!(stage.commit_end <= core.bytes.len());
            let mut cursor = stage.start;
            let mut filled = vec![false; stage.word_count];
            for fill in &stage.fills {
                assert_eq!(fill.start, cursor);
                cursor = fill.end;
                let dst = stage.first_word + fill.to;
                let actual = &core.bytes[fill.start..fill.end];
                match &fill.kind {
                    FillKind::Copy(source) => {
                        assert_eq!(source.word_count, fill.word_count);
                        assert_eq!(source.whole, source.path.is_empty());
                        assert!(source.first_word + source.word_count <= output.local_words);
                        assert_eq!(
                            actual,
                            copy_bytes(dst, source.first_word, source.word_count)
                        );
                    }
                    FillKind::Immediate { kind, bits } => {
                        assert!(kind.canonical(*bits));
                        assert_eq!(fill.word_count, 1);
                        let mut expected = vec![0x48, 0xb8];
                        expected.extend_from_slice(&bits.to_le_bytes());
                        expected.extend(lane_bytes(false, dst));
                        assert_eq!(actual, expected);
                    }
                    FillKind::Scalar(kind) => {
                        assert_eq!(fill.word_count, 1);
                        assert!(actual.ends_with(&lane_bytes(false, dst)), "{kind:?}");
                    }
                }
                for written in &mut filled[fill.to..fill.to + fill.word_count] {
                    assert!(!*written);
                    *written = true;
                }
            }
            assert!(filled.into_iter().all(|lane| lane));
            assert_eq!(cursor, stage.end);
            let actual = &core.bytes[stage.commit_start..stage.commit_end];
            if let Some(dst) = &stage.destination {
                assert_eq!(dst.ty, stage.ty);
                assert_eq!(dst.word_count, stage.word_count);
                assert_eq!(dst.whole, dst.path.is_empty());
                assert!(dst.first_word + dst.word_count <= output.local_words);
                assert_eq!(
                    actual,
                    copy_bytes(dst.first_word, stage.first_word, stage.word_count)
                );
            } else {
                assert_eq!(stage.word_count, 1);
                assert_eq!(actual, lane_bytes(true, stage.first_word));
            }
            for site in stage.bounds.iter().chain(stage.destination_bound.iter()) {
                assert_eq!(site.kind, CheckKind::Bounds);
                assert!(proof.check_proved("main", site.id));
                assert!(
                    core.guards
                        .iter()
                        .any(|g| g.site == *site && !g.machine_guard)
                );
            }
            for root in &stage.len_roots {
                assert!(*root < proof.program().functions[0].locals.len());
            }
        }
    }

    #[test]
    fn exact_record_copy_and_nested_partial_commit_use_separate_stage() {
        let source = "struct Inner{x:i16,ok:bool} struct Root{left:Inner,right:Inner} #[verified] #[total] fn main()->i16 ensures{result==42}{let mut r:Root=new Root{left:new Inner{x:42,ok:true},right:new Inner{x:7,ok:false}};let copy:Root=r;r.right=r.left;r.left.x=9;return copy.left.x;}";
        let proof = verify(source).unwrap();
        let output = emit_copy(&proof).unwrap();
        audit(&proof, &output);
        assert_eq!(output.stage_words, 4);
        assert!(output.stages.iter().any(|stage| {
            stage.word_count == 4
                && stage.fills.iter().any(
                    |fill| matches!(&fill.kind, FillKind::Copy(source) if source.word_count==4),
                )
        }));
        assert!(output.stages.iter().any(|stage| {
            stage
                .destination
                .as_ref()
                .is_some_and(|dst| dst.path == [ProjectionStep::Field(1)])
        }));
        assert!(output.stages.iter().any(|stage| {
            stage
                .destination
                .as_ref()
                .is_some_and(|dst| dst.path == [ProjectionStep::Field(0), ProjectionStep::Field(0)])
        }));
    }

    #[test]
    fn exact_constant_array_projection_checks_and_self_copy_snapshot() {
        let source = "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;3]=[1,2,42];let b:[u64;3]=a;a[0]=b[2];return a[0];}";
        let proof = verify(source).unwrap();
        let output = emit_copy(&proof).unwrap();
        audit(&proof, &output);
        assert_eq!(output.stage_words, 3);
        assert!(output.stages.iter().any(|stage| {
            stage.destination_bound.is_some()
                && stage
                    .destination
                    .as_ref()
                    .is_some_and(|dst| dst.path == [ProjectionStep::Element(0)])
        }));
        assert!(output.stages.iter().any(|stage|!stage.bounds.is_empty()&&stage.fills.iter().any(|fill|matches!(&fill.kind,FillKind::Copy(src) if src.path==[ProjectionStep::Element(2)]))));

        let proof=verify("#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}").unwrap();
        let output = emit_copy(&proof).unwrap();
        audit(&proof, &output);
        assert!(output.stages.iter().any(|stage|stage.destination.as_ref().is_some_and(|dst|stage.fills.iter().any(|fill|matches!(&fill.kind,FillKind::Copy(src) if src.local==dst.local&&src.first_word==dst.first_word&&src.word_count==dst.word_count)))));
    }

    #[test]
    fn shared_scalar_width_emission_uses_exact_separate_scratch_bank() {
        let proof=verify("struct P{a:u16,b:u16} #[verified] #[total] fn main()->u16 ensures{result==42}{let p:P=new P{a:40,b:2};let x:u16=p.a;let y:u16=p.b;return x+y;}").unwrap();
        let output = emit_copy(&proof).unwrap();
        audit(&proof, &output);
        assert!(output.scalar_words > 0);
        let stage = output
            .stages
            .iter()
            .find(|stage| {
                stage
                    .fills
                    .iter()
                    .any(|fill| matches!(fill.kind, FillKind::Scalar(_)))
            })
            .unwrap();
        let fill = stage
            .fills
            .iter()
            .find(|fill| matches!(fill.kind, FillKind::Scalar(_)))
            .unwrap();
        let bytes = &output.core.bytes[fill.start..fill.end];
        let first_scratch = output.local_words + output.stage_words;
        assert!(
            bytes
                .windows(7)
                .any(|w| w == lane_bytes(false, first_scratch))
        );
        let guard = output
            .core
            .guards
            .iter()
            .find(|g| g.site.kind == CheckKind::Overflow)
            .unwrap();
        assert!(!guard.machine_guard);
        assert!(output.core.bytes[guard.start..guard.end].ends_with(&[0x48, 0x01, 0xc8]));
    }

    #[test]
    fn empty_copy_and_len_preserve_nominal_source_without_access() {
        let proof=verify("#[verified] #[total] fn main()->u64 ensures{result==0}{let a:[u8;0]=[];let b:[u8;0]=a;return b.len();}").unwrap();
        let output = emit_copy(&proof).unwrap();
        audit(&proof, &output);
        let empties = output
            .stages
            .iter()
            .filter(|stage| stage.word_count == 0)
            .collect::<Vec<_>>();
        assert!(!empties.is_empty());
        for stage in empties {
            assert_eq!(stage.start, stage.end);
            assert_eq!(stage.commit_start, stage.commit_end);
            assert!(
                stage
                    .destination
                    .as_ref()
                    .is_some_and(|dst| dst.word_count == 0 && dst.ty == stage.ty)
            );
        }
        assert!(
            output
                .stages
                .iter()
                .any(|stage| !stage.len_roots.is_empty())
        );
    }

    #[test]
    fn no_dynamic_index_or_scalar_fallback_to_copy_emission() {
        let proof=verify("#[verified] #[total] fn main()->u8 ensures{result==42}{let a:[u8;2]=[7,42];let i:u64=1;return a[i];}").unwrap();
        assert!(emit_copy(&proof).is_err());
        let proof =
            verify("#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}").unwrap();
        assert!(emit_copy(&proof).is_err());
    }
}

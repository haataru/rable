//! Source-only private FileFold and FileFoldReport own O0 ABI plan.
//! Existing conditional ordinary evidence, original acquisition CFG and
//! observer-visible scratch geometry remain distinct. This is not a
//! generalized stack/pointer ABI, object, execution or publication path.
use super::{asm::Register, word_width::WordKind};
use rable_logic::file_fold::{
    PrivateFileFoldAbi, PrivateFileFoldReportAbi, VerifiedFileFold, VerifiedFileFoldReport,
};
#[cfg(test)]
use rable_mir::file_validator::FileValidatorPlan;
use rable_mir::{
    Function, Ty,
    byte_buffer::{Exit, LocalType, Op, Operand},
    file_validator::{self, FileValidatorOp},
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 file-fold ABI: {why}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Region {
    /// Offset from the caller RSP after its aligned prologue.
    pub(super) offset: u32,
    pub(super) storage: u32,
    pub(super) active: u32,
}
impl Region {
    pub(super) fn byte(self, index: u32) -> R<u32> {
        if index >= self.active {
            return Err(err("region active extent exceeded"));
        }
        self.offset
            .checked_add(index)
            .ok_or_else(|| err("region byte overflow"))
    }
    pub(super) fn word(self, index: usize) -> R<u32> {
        let n = u32::try_from(index)
            .ok()
            .and_then(|i| i.checked_mul(8))
            .ok_or_else(|| err("region word overflow"))?;
        if !self.offset.is_multiple_of(8) || n.checked_add(8).is_none_or(|v| v > self.active) {
            return Err(err("region full word exceeds active extent"));
        }
        self.byte(n)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Transport {
    Register(Register),
    /// Caller RSP + offset, callee RBP + offset + 16.
    Stack {
        caller: u32,
        callee: u32,
    },
}
fn transport(position: usize) -> R<Transport> {
    if position < 6 {
        Ok(Transport::Register(
            Register::sysv_argument(position).map_err(|why| format!("{why:?}"))?,
        ))
    } else if position < 12 {
        let caller = 8 * (position as u32 - 6);
        Ok(Transport::Stack {
            caller,
            callee: caller + 16,
        })
    } else {
        Err(err("fold argument ordinal beyond 12"))
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Role {
    Init,
    Step,
    Finish,
    Format,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Arg {
    HiddenResult(Region),
    Committed {
        lane: usize,
        slot: u32,
        kind: WordKind,
    },
    Chunk {
        lane: usize,
        slot: u32,
    },
}
#[derive(Debug)]
pub(super) struct Call<'a> {
    pub(super) role: Role,
    pub(super) source_index: usize,
    pub(super) source: &'a Function,
    pub(super) arguments: Vec<(Arg, Transport)>,
    #[cfg(test)]
    pub(super) result: Option<Region>,
    #[cfg(test)]
    result_kinds: Vec<WordKind>,
}
#[cfg(test)]
impl Call<'_> {
    /// Aggregate callers require full zero sentinel and a completely
    /// overwritten fresh result; no partial/old-lane reuse. Scalar Finish
    /// returns exactly one full u8 application status (0..127).
    pub(super) fn check_return(&self, raw: u64, writes: &[u64]) -> R<()> {
        if let Some(region) = self.result {
            if raw != 0
                || writes.len() != region.active as usize / 8
                || writes.len() != self.result_kinds.len()
                || writes
                    .iter()
                    .zip(&self.result_kinds)
                    .any(|(&w, k)| !k.canonical(w))
                || (self.role == Role::Format && writes.get(2).is_none_or(|&n| n > 16))
            {
                return Err(err(
                    "aggregate return sentinel/extent/canonical lanes differ",
                ));
            }
        } else if raw > 127 || !writes.is_empty() {
            return Err(err("Finish status or unexpected hidden result"));
        }
        Ok(())
    }
}
#[derive(Debug)]
pub(super) struct FoldFrame {
    pub(super) frame_bytes: u32,
    pub(super) slot_offset: u32,
    pub(super) slot_bytes: u32,
    pub(super) outgoing: Region,
    pub(super) snapshot: Region,
    pub(super) committed: Region,
    pub(super) proposal: Region,
    pub(super) report: Option<Region>,
    pub(super) roles: Region,
    pub(super) stages: Region,
    pub(super) chunk: Region,
    pub(super) locals: usize,
}
impl FoldFrame {
    pub(super) fn role(&self, id: usize) -> R<u32> {
        self.roles.word(id)
    }
    pub(super) fn rbp_disp(&self, rsp_offset: u32) -> R<i32> {
        if rsp_offset >= self.frame_bytes {
            return Err(err("frame offset outside reservation"));
        }
        Ok(rsp_offset as i32 - self.frame_bytes as i32)
    }
}
#[derive(Debug)]
pub(super) enum Evidence<'a> {
    Fold(PrivateFileFoldAbi<'a>),
    Report(PrivateFileFoldReportAbi<'a>),
}
impl<'a> Evidence<'a> {
    pub(super) fn fold(&self) -> &PrivateFileFoldAbi<'a> {
        match self {
            Self::Fold(a) => a,
            Self::Report(a) => a.fold(),
        }
    }
}
#[derive(Debug)]
pub(super) struct FoldAbi<'a> {
    pub(super) evidence: Evidence<'a>,
    pub(super) frame: FoldFrame,
    pub(super) state_type: &'a Ty,
    pub(super) state: Vec<WordKind>,
    pub(super) calls: Vec<Call<'a>>,
    pub(super) snapshot_site: (usize, usize),
    pub(super) application_block: usize,
}
fn frame(evidence: &Evidence<'_>) -> R<FoldFrame> {
    let a = evidence.fold();
    let scratch = a.scratch();
    let report = match evidence {
        Evidence::Fold(_) => None,
        Evidence::Report(r) => Some(r.scratch()),
    };
    let slot_bytes = report.map_or(scratch.slot_bytes, |r| r.slot_bytes);
    let args = a
        .step_argument_words()
        .max(a.finish_argument_words())
        .max(a.init_argument_words())
        .max(if let Evidence::Report(r) = evidence {
            r.formatter_argument_words()
        } else {
            0
        });
    if !(1..=8).contains(&scratch.state_words)
        || args > 12
        || scratch.snapshot_bytes > 4096
        || scratch.snapshot_storage_bytes != scratch.snapshot_bytes.div_ceil(8) * 8
        || scratch.committed_offset != scratch.snapshot_storage_bytes
        || scratch.proposal_offset != scratch.committed_offset + 8 * scratch.state_words as u32
        || scratch.slot_bytes != scratch.proposal_offset + 8 * scratch.state_words as u32
        || report.is_some_and(|r| {
            r.report_offset != scratch.slot_bytes
                || r.report_bytes != 24
                || r.slot_bytes != scratch.slot_bytes + 24
        })
    {
        return Err(err("sealed explicit scratch geometry differs"));
    }
    let outgoing_bytes = 8 * args.saturating_sub(6) as u32;
    let slot_offset = outgoing_bytes;
    let region = |relative, storage, active| Region {
        offset: slot_offset + relative,
        storage,
        active,
    };
    let locals = a.acquisition().locals.len();
    let roles_bytes = u32::try_from(locals).map_err(|_| err("source locals count"))? * 8;
    let roles = Region {
        offset: slot_offset + slot_bytes,
        storage: roles_bytes,
        active: roles_bytes,
    };
    let stages = Region {
        offset: roles.offset + roles.storage,
        storage: 8 * args as u32,
        active: 8 * args as u32,
    };
    let chunk = Region {
        offset: stages.offset + stages.storage,
        storage: 24,
        active: 24,
    };
    // Additional fixed scratch for loop counters, metadata checks, and
    // retained Finish status. These are never observer-visible slots.
    let frame_bytes = (chunk.offset + chunk.storage + 8 * 8).div_ceil(16) * 16;
    if frame_bytes > 8192 {
        return Err(err("bounded dedicated fold caller frame exceeds 8KiB"));
    }
    let state_bytes = 8 * scratch.state_words as u32;
    Ok(FoldFrame {
        frame_bytes,
        slot_offset,
        slot_bytes,
        outgoing: Region {
            offset: 0,
            storage: outgoing_bytes,
            active: outgoing_bytes,
        },
        snapshot: region(0, scratch.snapshot_storage_bytes, scratch.snapshot_bytes),
        committed: region(scratch.committed_offset, state_bytes, state_bytes),
        proposal: region(scratch.proposal_offset, state_bytes, state_bytes),
        report: report.map(|r| region(r.report_offset, r.report_bytes, r.report_bytes)),
        roles,
        stages,
        chunk,
        locals,
    })
}
fn plan<'a>(evidence: Evidence<'a>) -> R<FoldAbi<'a>> {
    let a = evidence.fold();
    let source = a.acquisition();
    file_validator::check(source).map_err(|why| format!("{why:?}"))?;
    if source.path.as_slice() != b"input.txt"
        || source.limit > 4096
        || a.bounds().max_file_reads != source.limit + 1
        || a.bounds().max_snapshot_reads != source.limit
        || a.bounds().max_chunks != source.limit.div_ceil(16)
        || a.bounds().max_helper_calls != a.bounds().max_chunks + 2
    {
        return Err(err("exact original fixed-path bounds differ"));
    }
    let i = &source.ids;
    if source.locals.get(i.file) != Some(&LocalType::File)
        || [i.path, i.main, i.probe]
            .iter()
            .any(|&v| source.locals.get(v) != Some(&LocalType::Owner))
        || [i.path, i.file, i.main, i.probe]
            .into_iter()
            .collect::<BTreeSet<_>>()
            .len()
            != 4
    {
        return Err(err("original distinct resource roles differ"));
    }
    let cleanup = source
        .blocks
        .get(source.cutpoint.cleanup)
        .ok_or_else(|| err("cleanup cutpoint absent"))?;
    if !matches!(cleanup.ops.as_slice(),
        [FileValidatorOp::Base(Op::FileClose{file,success}),FileValidatorOp::Base(Op::Drop{owner:probe}),FileValidatorOp::Base(Op::Drop{owner:main}),..]
        if (*file,*success,*probe,*main)==(i.file,i.closed,i.probe,i.main))
    {
        return Err(err(
            "snapshot not after consuming close/probe drop and before main drop",
        ));
    }
    let sites = source
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.exit == Exit::Return(Some(Operand::Local(i.primary))))
        .map(|(n, _)| n)
        .collect::<Vec<_>>();
    if sites != [25] {
        return Err(err("exact application cutpoint differs"));
    }
    let snapshot_site = (source.cutpoint.cleanup, 2);
    let entries = a.entries();
    let roots = a.roots();
    let state_type = entries.state_ty;
    let state = a
        .state_fields()
        .iter()
        .map(|(_, ty)| WordKind::from_ty(ty).map_err(|why| format!("{why:?}")))
        .collect::<R<Vec<_>>>()?;
    let frame = frame(&evidence)?;
    let mut calls = Vec::new();
    let mut add_call = |role: Role,
                        source_index: usize,
                        f: &'a Function,
                        result: Option<Region>,
                        chunk: bool|
     -> R<()> {
        let program = if role == Role::Format {
            let Evidence::Report(r) = &evidence else {
                return Err(err("formatter absent"));
            };
            r.formatter_program()
        } else {
            a.program()
        };
        if program
            .functions
            .get(source_index)
            .is_none_or(|g| !std::ptr::eq(g, f))
            || !f.total
            || !f.verified
        {
            return Err(err("exact selected original helper differs"));
        }
        let mut arguments = Vec::new();
        if let Some(region) = result {
            arguments.push(Arg::HiddenResult(region));
        }
        if role != Role::Init {
            for (lane, &kind) in state.iter().enumerate() {
                arguments.push(Arg::Committed {
                    lane,
                    slot: frame.committed.word(lane)?,
                    kind,
                });
            }
        }
        if chunk {
            for lane in 0..3 {
                arguments.push(Arg::Chunk {
                    lane,
                    slot: frame.chunk.word(lane)?,
                });
            }
        }
        let params = f
            .params
            .iter()
            .map(|&id| {
                f.locals
                    .get(id)
                    .map(|l| &l.ty)
                    .ok_or_else(|| err("formal absent"))
            })
            .collect::<R<Vec<_>>>()?;
        let expected = match role {
            Role::Init => vec![],
            Role::Step => vec![state_type, &Ty::U64, &Ty::U64, &Ty::U64],
            Role::Finish | Role::Format => vec![state_type],
        };
        if params != expected
            || match role {
                Role::Init | Role::Step => f.ret != *state_type,
                Role::Finish => f.ret != Ty::U8,
                Role::Format => f.ret.record_layout().is_none_or(|l| l.words != 3),
            }
        {
            return Err(err("exact nominal helper formals/results differ"));
        }
        let arguments = arguments
            .into_iter()
            .enumerate()
            .map(|(i, arg)| {
                frame.stages.word(i)?;
                let t = transport(i)?;
                if let Transport::Stack { caller, .. } = t
                    && caller + 8 > frame.outgoing.active
                {
                    return Err(err("outgoing stack arg outside reserved area"));
                }
                Ok((arg, t))
            })
            .collect::<R<Vec<_>>>()?;
        calls.push(Call {
            role,
            source_index,
            source: f,
            arguments,
            #[cfg(test)]
            result,
            #[cfg(test)]
            result_kinds: match role {
                Role::Init | Role::Step => state.clone(),
                Role::Finish => vec![],
                Role::Format => {
                    vec![WordKind::from_ty(&Ty::U64).map_err(|why| format!("{why:?}"))?; 3]
                }
            },
        });
        Ok(())
    };
    add_call(
        Role::Init,
        roots.init,
        entries.init,
        Some(frame.committed),
        false,
    )?;
    add_call(
        Role::Step,
        roots.step,
        entries.step,
        Some(frame.proposal),
        true,
    )?;
    add_call(Role::Finish, roots.finish, entries.finish, None, false)?;
    if let Evidence::Report(r) = &evidence {
        if r.max_write_calls() != 16 || r.write_failure_status() != 136 {
            return Err(err("existing report runtime extent/status differs"));
        }
        add_call(
            Role::Format,
            r.formatter_index(),
            r.formatter(),
            frame.report,
            false,
        )?;
    }
    Ok(FoldAbi {
        evidence,
        frame,
        state_type,
        state,
        calls,
        snapshot_site,
        application_block: 25,
    })
}
pub(super) fn plan_fold(proof: &VerifiedFileFold) -> R<FoldAbi<'_>> {
    plan(Evidence::Fold(proof.private_abi()?))
}
pub(super) fn plan_report(proof: &VerifiedFileFoldReport) -> R<FoldAbi<'_>> {
    plan(Evidence::Report(proof.private_abi()?))
}

/// Snapshot only after the actual close succeeds, and while the exact
/// main owner is still live. The active prefix, not its reserved tail,
/// is readable. 0/1 acquisition classifier are both binary input success.
#[cfg(test)]
pub(super) fn snapshot_extent(plan: &FileValidatorPlan, roles: &[u64]) -> R<Option<u64>> {
    let i = &plan.ids;
    let get = |id| {
        roles
            .get(id)
            .copied()
            .ok_or_else(|| err("snapshot role absent"))
    };
    let primary = get(i.primary)?;
    let closed = get(i.closed)?;
    if primary > 1 || closed != 1 {
        return Ok(None);
    }
    if [i.path, i.file, i.probe]
        .into_iter()
        .any(|id| get(id) != Ok(0))
        || get(i.complete)? != 1
        || get(i.total)? > plan.limit
    {
        return Err(err("snapshot lifecycle differs"));
    }
    let main = get(i.main)?;
    if (plan.limit == 0 && main != 0) || (plan.limit > 0 && !(1..=i64::MAX as u64).contains(&main))
    {
        return Err(err("snapshot main owner differs"));
    }
    Ok(Some(get(i.total)?))
}
#[cfg(test)]
pub(super) fn application_extent(plan: &FileValidatorPlan, roles: &[u64], copied: u64) -> R<u64> {
    let i = &plan.ids;
    let get = |id| {
        roles
            .get(id)
            .copied()
            .ok_or_else(|| err("application role absent"))
    };
    if [i.path, i.file, i.probe, i.main]
        .into_iter()
        .any(|id| get(id) != Ok(0))
        || get(i.complete)? != 1
        || get(i.closed)? != 1
        || get(i.primary)? > 1
        || get(i.total)? != copied
        || copied > plan.limit
    {
        return Err(err(
            "application before all resource cleanup or snapshot extent differs",
        ));
    }
    Ok(copied)
}
/// Reference-only exact positive chunk packing from actual snapshot bytes.
#[cfg(test)]
pub(super) fn next_chunk(snapshot: &[u8], offset: usize) -> R<Option<[u64; 3]>> {
    if snapshot.len() > 4096
        || offset > snapshot.len()
        || !offset.is_multiple_of(16) && offset != snapshot.len()
    {
        return Err(err("chunk position/length outside fixed fold"));
    }
    if offset == snapshot.len() {
        return Ok(None);
    }
    let bytes = &snapshot[offset..(offset + 16).min(snapshot.len())];
    let mut packed = [0u8; 16];
    packed[..bytes.len()].copy_from_slice(bytes);
    Ok(Some([
        u64::from_le_bytes(packed[..8].try_into().expect("fixed lane")),
        u64::from_le_bytes(packed[8..].try_into().expect("fixed lane")),
        bytes.len() as u64,
    ]))
}

/// Report-only exact one-byte progress protocol; no subsequent request
/// after ordinary write failure and no speculative inactive byte read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(test)]
pub(super) struct ReportProgress {
    words: [u64; 3],
    application: u8,
    written: usize,
    failed: bool,
}
#[cfg(test)]
impl ReportProgress {
    pub(super) fn new(
        format: &Call<'_>,
        sentinel: u64,
        words: [u64; 3],
        application: u64,
    ) -> R<Self> {
        if format.role != Role::Format || application > 127 {
            return Err(err("report formatter or application status differs"));
        }
        format.check_return(sentinel, &words)?;
        Ok(Self {
            words,
            application: application as u8,
            written: 0,
            failed: false,
        })
    }
    pub(super) fn next(&self) -> Option<u8> {
        if self.failed || self.written >= self.words[2] as usize {
            None
        } else {
            Some(self.words[self.written / 8].to_le_bytes()[self.written % 8])
        }
    }
    pub(super) fn reply(&mut self, byte: u8, raw: u64) -> R<()> {
        if self.next() != Some(byte) {
            return Err(err("write outside exact active report byte"));
        }
        match raw {
            0 => self.written += 1,
            u64::MAX => self.failed = true,
            _ => return Err(err("unknown full-word write reply")),
        }
        Ok(())
    }
    pub(super) fn completion(&self) -> Option<(u8, usize)> {
        if self.failed {
            Some((136, self.written))
        } else if self.written == self.words[2] as usize {
            Some((self.application, self.written))
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    const SOURCE: &str = r#"
struct State {count:u64, check:u64, tag:i8, small:i16, medium:i32, wide:i64, top:u32, flag:bool}
#[verified] #[total] fn fold_init()->State {
    return new State {count:0,check:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,top:4294967295,flag:true};
}
#[verified] #[total] fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096} requires{used>=1 && used<=16} {
    let mut count:u64=s.count+used;
    if count>4096 {count=4096;}
    return new State {count:count,check:0,tag:s.tag,small:s.small,medium:s.medium,wide:s.wide,top:s.top,flag:!s.flag};
}
#[verified] #[total] fn fold_finish(s:State)->u8 ensures{result<=127} {return 42;}
"#;
    #[test]
    fn exact_eight_word_nominal_state_and_max_snapshot_geometry() {
        let pure =
            rable_mir::pure_file_fold::lower_standalone(&rable_syntax::parse(SOURCE).unwrap())
                .unwrap();
        for n in [0, 17, 4096] {
            let proof = verify_fixed_file_fold(&pure, n).unwrap();
            let abi = plan_fold(&proof).unwrap();
            let fold = abi.evidence.fold();
            let s = fold.scratch();
            assert!(std::ptr::eq(fold.program(), proof.projection()));
            assert!(std::ptr::eq(abi.state_type, fold.entries().state_ty));
            assert_eq!(abi.state.len(), 8);
            assert_eq!(abi.calls.len(), 3);
            let f = &abi.frame;
            assert_eq!(f.slot_bytes, s.slot_bytes);
            assert_eq!(f.outgoing.active, 48);
            assert_eq!(f.slot_offset, 48);
            assert_eq!(f.snapshot.active, n as u32);
            assert_eq!(f.committed.offset, f.slot_offset + s.committed_offset);
            assert_eq!(f.proposal.offset, f.slot_offset + s.proposal_offset);
            assert_eq!(f.proposal.offset + 64, f.roles.offset);
            assert_eq!(f.locals, fold.acquisition().locals.len());
            assert!(f.role(f.locals).is_err());
            assert!(f.rbp_disp(f.role(0).unwrap()).unwrap() < 0);
            assert_eq!(f.report, None);
            assert!(f.frame_bytes.is_multiple_of(16));
            assert!(f.snapshot.byte(n as u32).is_err());
            assert!(f.snapshot.word(n.div_ceil(8) as usize).is_err());
            assert_eq!(abi.calls[0].source_index, fold.roots().init);
            assert!(std::ptr::eq(abi.calls[0].source, fold.entries().init));
            assert_eq!(abi.calls[0].arguments[0].0, Arg::HiddenResult(f.committed));
            assert_eq!(abi.calls[1].arguments[0].0, Arg::HiddenResult(f.proposal));
            assert_eq!(abi.calls[1].arguments.len(), 12);
            assert_eq!(
                abi.calls[1].arguments[6].1,
                Transport::Stack {
                    caller: 0,
                    callee: 16
                }
            );
            assert_eq!(
                abi.calls[1].arguments[11].1,
                Transport::Stack {
                    caller: 40,
                    callee: 56
                }
            );
            assert_eq!(abi.calls[2].arguments.len(), 8);
            let mut observed = [
                0,
                0,
                (-128i64) as u64,
                (-32768i64) as u64,
                (-2147483648i64) as u64,
                i64::MIN as u64,
                u32::MAX as u64,
                1,
            ];
            assert!(abi.calls[0].check_return(0, &observed).is_ok());
            observed[2] = 128;
            assert!(abi.calls[0].check_return(0, &observed).is_err());
            assert!(abi.calls[0].check_return(0, &observed[..7]).is_err());
            assert!(abi.calls[2].check_return(127, &[]).is_ok());
            assert!(abi.calls[2].check_return(128, &[]).is_err());
            assert_eq!(abi.snapshot_site, (fold.acquisition().cutpoint.cleanup, 2));
            assert_eq!(abi.application_block, 25);
        }
    }
    #[test]
    fn snapshot_cleanup_short_chunk_and_separate_formatter_region() {
        let text = format!(
            "{SOURCE}\nstruct Report{{lo:u64,hi:u64,used:u64}}\n#[verified] #[total] fn fold_report(s:State)->Report{{return new Report{{lo:0,hi:0,used:0}};}}"
        );
        let pure = rable_mir::pure_file_fold::lower_report_standalone(
            &rable_syntax::parse(&text).unwrap(),
        )
        .unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 17).unwrap();
        let abi = plan_report(&proof).unwrap();
        let Evidence::Report(view) = &abi.evidence else {
            panic!("report");
        };
        let call = &abi.calls[3];
        assert_eq!(call.source_index, view.formatter_index());
        assert!(std::ptr::eq(call.source, view.formatter()));
        let r = abi.frame.report.unwrap();
        assert_eq!(
            r.offset,
            abi.frame.slot_offset + view.scratch().report_offset
        );
        assert_eq!(r.storage, 24);
        assert_eq!(call.arguments[0].0, Arg::HiddenResult(r));
        assert_eq!(r.offset + r.storage, abi.frame.roles.offset);
        assert_eq!(call.arguments.len(), 9);
        assert!(call.check_return(0, &[0, 0, 16]).is_ok());
        assert!(call.check_return(0, &[0, 0, 17]).is_err());
        assert!(call.check_return(1, &[0, 0, 0]).is_err());
        let mut progress = ReportProgress::new(call, 0, [0x6261, 0, 2], 42).unwrap();
        assert_eq!(progress.next(), Some(97));
        assert!(progress.reply(98, 0).is_err());
        progress.reply(97, 0).unwrap();
        assert_eq!(progress.completion(), None);
        assert!(progress.reply(98, 2).is_err());
        progress.reply(98, u64::MAX).unwrap();
        assert_eq!(progress.completion(), Some((136, 1)));
        assert_eq!(progress.next(), None);
        assert!(progress.reply(98, 0).is_err());
        assert_eq!(
            ReportProgress::new(call, 0, [0, 0, 0], 42)
                .unwrap()
                .completion(),
            Some((42, 0))
        );
        let p = view.fold().acquisition();
        let i = &p.ids;
        let mut roles = vec![0; p.locals.len()];
        roles[i.complete] = 1;
        roles[i.closed] = 1;
        roles[i.primary] = 1;
        roles[i.total] = 17;
        roles[i.main] = 33;
        assert_eq!(snapshot_extent(p, &roles).unwrap(), Some(17));
        assert!(application_extent(p, &roles, 17).is_err());
        roles[i.main] = 0;
        assert_eq!(application_extent(p, &roles, 17).unwrap(), 17);
        assert!(application_extent(p, &roles, 16).is_err());
        roles[i.closed] = 0;
        assert_eq!(snapshot_extent(p, &roles).unwrap(), None);
        assert!(application_extent(p, &roles, 17).is_err());
        let snapshot = (0..17).collect::<Vec<u8>>();
        assert_eq!(
            next_chunk(&snapshot, 0).unwrap(),
            Some([0x0706050403020100, 0x0f0e0d0c0b0a0908, 16])
        );
        assert_eq!(next_chunk(&snapshot, 16).unwrap(), Some([16, 0, 1]));
        assert_eq!(next_chunk(&snapshot, 17).unwrap(), None);
        assert!(next_chunk(&snapshot, 15).is_err());
        assert!(next_chunk(&snapshot, 18).is_err());
    }
}

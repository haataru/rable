//! Original bounded multi-line StreamReport effect caller migration plan.
//! Exact conditional aggregate source evidence, persistent committed state,
//! fresh proposal, fixed byte-runtime sites, rollback/stop boundaries. No
//! own callback, machine emitter, linker, public route or host execution.
#[cfg(test)]
use super::io_abi::check_line_tuple;
use super::{
    asm::{FrameLayout, Register, StackSlot},
    word_width::WordKind,
};
use rable_logic::{PrivateStreamAbi, VerifiedStreamTransition};
use rable_mir::{Function, Ty, pure_line_io as line};
#[cfg(test)]
use rable_semantics::RepeatedStreamStop;
use rable_semantics::bounded_multi_line_reference as reference;
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 stream-report ABI: {why}")
}

pub(super) const LINES: usize = 32;
pub(super) const READS: usize = 544;
pub(super) const WRITES: usize = 512;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Region {
    /// Physical byte offset from the caller RSP after allocation.
    pub(super) start: usize,
    pub(super) words: usize,
}
impl Region {
    pub(super) fn end(self) -> usize {
        self.start + self.words * 8
    }
    pub(super) fn word(self, lane: usize) -> R<usize> {
        if lane >= self.words {
            return Err(err("region word outside exact extent"));
        }
        Ok(self.start + 8 * lane)
    }
}
#[derive(Debug)]
pub(super) struct Frame {
    pub(super) layout: FrameLayout,
    /// Repeated observer's descriptor excludes the rounded outgoing bank.
    pub(super) frame_size: u32,
    pub(super) slot_offset: u32,
    pub(super) slot_size: u32,
    pub(super) outgoing: Region,
    pub(super) committed: Region,
    pub(super) proposal: Region,
    pub(super) line: Region,
    pub(super) stages: Region,
    pub(super) report: Region,
    pub(super) attempts: Region,
}
impl Frame {
    fn new(n: usize) -> R<Self> {
        if !(1..=8).contains(&n) {
            return Err(err("state lane count outside original bound"));
        }
        // Exact unchanged observer: args n+5 includes hidden result;
        // register ordinals 0..5, stack remainder ascending and aligned.
        let outgoing_bytes = ((n + 5).saturating_sub(6) * 8).next_multiple_of(16);
        let outgoing = Region {
            start: 0,
            words: outgoing_bytes / 8,
        };
        let committed = Region {
            start: outgoing.end(),
            words: n,
        };
        let proposal = Region {
            start: committed.end(),
            words: n + 5,
        };
        let slot_size = (2 * n + 5) * 8;
        let line = Region {
            start: proposal.end(),
            words: 4,
        };
        let stages = Region {
            start: line.end(),
            words: n + 5,
        };
        let report = Region {
            start: stages.end(),
            words: 5,
        };
        let attempts = Region {
            start: report.end(),
            words: 1,
        };
        let allocation = attempts.end().next_multiple_of(16);
        let frame_size = allocation - outgoing_bytes;
        if frame_size > 4096 || proposal.end() - committed.start != slot_size {
            return Err(err("original repeated observer geometry differs"));
        }
        let layout = FrameLayout::new(allocation / 8).map_err(|why| format!("{why:?}"))?;
        if layout.frame_bytes() as usize != allocation {
            return Err(err("actual aligned stack size differs"));
        }
        Ok(Self {
            layout,
            frame_size: frame_size as u32,
            slot_offset: 0,
            slot_size: slot_size as u32,
            outgoing,
            committed,
            proposal,
            line,
            stages,
            report,
            attempts,
        })
    }
    pub(super) fn slot(&self, offset: usize) -> R<StackSlot> {
        let allocation = self.layout.frame_bytes() as usize;
        if !offset.is_multiple_of(8) || offset.checked_add(8).is_none_or(|end| end > allocation) {
            return Err(err("word outside repeated caller frame"));
        }
        self.layout
            .slot((allocation - offset) / 8 - 1)
            .map_err(|why| format!("{why:?}"))
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Transport {
    Register(Register),
    Stack { caller: usize, callee: usize },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Arg {
    Hidden(Region),
    State { lane: usize, kind: WordKind },
    Line { lane: usize, kind: WordKind },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Role {
    Init,
    Step,
}
#[derive(Debug)]
pub(super) struct Helper<'a> {
    pub(super) role: Role,
    pub(super) source_index: usize,
    pub(super) body: &'a Function,
    pub(super) symbol: &'static str,
    pub(super) args: Vec<(Arg, Transport)>,
    pub(super) result: Region,
}
#[derive(Debug)]
pub(super) struct Plan<'a> {
    pub(super) proof: &'a VerifiedStreamTransition,
    pub(super) abi: PrivateStreamAbi<'a>,
    pub(super) frame: Frame,
    pub(super) state_type: &'a Ty,
    pub(super) result_type: &'a Ty,
    pub(super) state: Vec<WordKind>,
    pub(super) helpers: [Helper<'a>; 2],
    pub(super) local_symbols: Vec<(usize, String)>,
    pub(super) read_sites: usize,
    pub(super) write_sites: usize,
}
#[cfg(test)]
impl Plan<'_> {
    /// Scoped exact pure proof is not an ordinary proof token. A subsequent
    /// backend must prove conditional aggregate closure and actual local
    /// calls; no fallback to a fabricated ordinary entry or old helper.
    pub(super) fn require_own_companion(&self) -> R<()> {
        Err(err(
            "checked own conditional stream aggregate companion unavailable",
        ))
    }
}
pub(super) fn prepare(proof: &VerifiedStreamTransition) -> R<Plan<'_>> {
    let abi = proof.private_abi()?;
    let entries = abi.entries();
    let n = abi.state_words();
    if reference::MAX_LINES != LINES
        || reference::MAX_READS != READS
        || reference::MAX_WRITES != WRITES
        || line::MAX_READS != 17
        || line::CAPACITY != 16
        || abi.step_argument_words() != n + 5
        || abi.step_result_words() != n + 5
        || abi.init_index() == abi.step_index()
        || abi
            .program()
            .functions
            .get(abi.init_index())
            .is_none_or(|f| !std::ptr::eq(f, entries.init))
        || abi
            .program()
            .functions
            .get(abi.step_index())
            .is_none_or(|f| !std::ptr::eq(f, entries.step))
        || abi.program().functions.iter().any(|f| f.name == "main")
    {
        return Err(err("original verified repeated source/bounds differ"));
    }
    let state = abi
        .state_fields()
        .iter()
        .map(|(_, ty)| WordKind::from_ty(ty).map_err(|why| format!("{why:?}")))
        .collect::<R<Vec<_>>>()?;
    let frame = Frame::new(n)?;
    let mut args = vec![(
        Arg::Hidden(frame.proposal),
        Transport::Register(Register::Rdi),
    )];
    for (lane, &kind) in state.iter().enumerate() {
        args.push((Arg::State { lane, kind }, transport(lane + 1, &frame)?));
    }
    for lane in 0..4 {
        let kind = WordKind::from_ty(&if lane == 3 { Ty::U8 } else { Ty::U64 })
            .map_err(|why| format!("{why:?}"))?;
        args.push((Arg::Line { lane, kind }, transport(n + 1 + lane, &frame)?));
    }
    if args.len() != n + 5 {
        return Err(err("exact flattened step arity differs"));
    }
    let helpers = [
        Helper {
            role: Role::Init,
            source_index: abi.init_index(),
            body: entries.init,
            symbol: "rable_fn_0",
            args: vec![(
                Arg::Hidden(frame.committed),
                Transport::Register(Register::Rdi),
            )],
            result: frame.committed,
        },
        Helper {
            role: Role::Step,
            source_index: abi.step_index(),
            body: entries.step,
            symbol: "rable_fn_1",
            args,
            result: frame.proposal,
        },
    ];
    let roots = [abi.init_index(), abi.step_index()];
    let mut reachable = BTreeSet::new();
    let mut work = roots.to_vec();
    while let Some(id) = work.pop() {
        let body = abi
            .program()
            .functions
            .get(id)
            .ok_or_else(|| err("original closure index absent"))?;
        if !reachable.insert(id) {
            continue;
        }
        for stmt in body.blocks.iter().flat_map(|b| &b.statements) {
            if let rable_mir::Statement::Call { function, .. } = stmt {
                let mut candidates = abi
                    .program()
                    .functions
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| f.name == *function);
                let (callee, _) = candidates
                    .next()
                    .ok_or_else(|| err("original closure call target absent"))?;
                if candidates.next().is_some() {
                    return Err(err("ambiguous original call target"));
                }
                work.push(callee);
            }
        }
    }
    if !reachable
        .iter()
        .any(|&i| std::ptr::eq(&abi.program().functions[i], entries.original_step))
    {
        return Err(err("original stream wrapper closure absent"));
    }
    let mut names = BTreeSet::new();
    let mut local_symbols = Vec::new();
    for (number, source_index) in roots
        .into_iter()
        .chain((0..abi.program().functions.len()).filter(|i| !roots.contains(i)))
        .enumerate()
    {
        let body = &abi.program().functions[source_index];
        if reachable.contains(&source_index) {
            if !body.verified || !body.total || !names.insert(body.name.as_str()) {
                return Err(err("exact original helper closure differs"));
            }
            local_symbols.push((source_index, format!("rable_fn_{number}")));
        }
    }
    if local_symbols.get(0..2)
        != Some(&[
            (roots[0], "rable_fn_0".to_owned()),
            (roots[1], "rable_fn_1".to_owned()),
        ])
    {
        return Err(err("original local observer roots differ"));
    }
    for &(id, _) in &local_symbols {
        for b in &abi.program().functions[id].blocks {
            for stmt in &b.statements {
                if let rable_mir::Statement::Call { function, .. } = stmt
                    && !names.contains(function.as_str())
                {
                    return Err(err("unbound original stored callback edge"));
                }
            }
        }
    }
    Ok(Plan {
        proof,
        abi,
        frame,
        state_type: entries.state_ty,
        result_type: entries.transition_ty,
        state,
        helpers,
        local_symbols,
        read_sites: 17,
        write_sites: 16,
    })
}
fn transport(i: usize, frame: &Frame) -> R<Transport> {
    if i < 6 {
        Ok(Transport::Register(
            Register::sysv_argument(i).map_err(|why| format!("{why:?}"))?,
        ))
    } else {
        let p = 8 * (i - 6);
        if p + 8 > frame.outgoing.end() {
            return Err(err("stack argument outside outgoing bank"));
        }
        Ok(Transport::Stack {
            caller: p,
            callee: p + 16,
        })
    }
}

/// Source-bound caller protocol, not an interpreter or machine observer.
/// The call result must already come from the exact selected compiled body
/// and fresh proposal bytes. This helper checks boundary representation and
/// commit/stop chronology; it never manufactures application results.
#[derive(Debug)]
#[cfg(test)]
pub(super) struct Pending {
    prior: Vec<u64>,
    next: Vec<u64>,
    pub(super) status: u8,
    source_stop: bool,
    kind: u8,
    attempts: usize,
    output: [u8; 16],
    used: usize,
    delivered: usize,
    failed: bool,
    invalid: bool,
}
#[cfg(test)]
fn canonical_state(plan: &Plan<'_>, state: &[u64]) -> bool {
    state.len() == plan.state.len() && state.iter().zip(&plan.state).all(|(&w, k)| k.canonical(w))
}
#[cfg(test)]
pub(super) fn initial(plan: &Plan<'_>, sentinel: u64, fresh: &[u64]) -> R<()> {
    if sentinel != 0 || !canonical_state(plan, fresh) {
        return Err(err(
            "initializer did not return exact canonical state lanes",
        ));
    }
    Ok(())
}
#[cfg(test)]
pub(super) fn empty_eof(input: [u64; 4]) -> R<Option<RepeatedStreamStop>> {
    check_line_tuple(input)?;
    Ok((input[3] == u64::from(line::EMPTY_EOF)).then_some(RepeatedStreamStop::EmptyEof))
}
#[cfg(test)]
impl Pending {
    pub(super) fn begin(
        plan: &Plan<'_>,
        prior: &[u64],
        attempts: usize,
        input: [u64; 4],
        sentinel: u64,
        fresh: &[u64],
    ) -> R<Self> {
        check_line_tuple(input)?;
        let n = plan.state.len();
        if attempts >= LINES
            || input[3] == u64::from(line::EMPTY_EOF)
            || sentinel != 0
            || !canonical_state(plan, prior)
            || fresh.len() != n + 5
            || !canonical_state(plan, &fresh[..n])
            || fresh[n + 2] > 16
            || fresh[n + 3] > 255
            || fresh[n + 4] > 1
        {
            return Err(err("step outside exact typed proposal/attempt bounds"));
        }
        let mut output = [0u8; 16];
        output[..8].copy_from_slice(&fresh[n].to_le_bytes());
        output[8..].copy_from_slice(&fresh[n + 1].to_le_bytes());
        Ok(Self {
            prior: prior.to_vec(),
            next: fresh[..n].to_vec(),
            status: fresh[n + 3] as u8,
            source_stop: fresh[n + 4] != 0,
            kind: input[3] as u8,
            attempts,
            output,
            used: fresh[n + 2] as usize,
            delivered: 0,
            failed: false,
            invalid: false,
        })
    }
    pub(super) fn next_byte(&self) -> Option<u8> {
        (!self.invalid && !self.failed && self.delivered < self.used)
            .then(|| self.output[self.delivered])
    }
    pub(super) fn reply(&mut self, byte: u8, raw: u64) -> R<()> {
        if self.next_byte() != Some(byte) {
            self.invalid = true;
            return Err(err("write outside exact active byte or after stop"));
        }
        match raw {
            0 => self.delivered += 1,
            u64::MAX => self.failed = true,
            _ => {
                self.invalid = true;
                return Err(err("unknown full-word write status"));
            }
        }
        Ok(())
    }
    pub(super) fn finish(self) -> R<Commit> {
        if self.invalid {
            return Err(err(
                "invalid machine write observation cannot commit or report ordinary failure",
            ));
        }
        if self.failed {
            return Ok(Commit {
                state: self.prior,
                committed: false,
                stop: Some(RepeatedStreamStop::WriteFailure),
                delivered: self.delivered,
            });
        }
        if self.delivered != self.used {
            return Err(err("missing modeled response is not complete output"));
        }
        // Only successful complete writes (including used=0) commit.
        // Transport line stop precedes source stop; source stop precedes
        // line cap. Application status, including 255, is never exit code.
        let stop = match self.kind {
            line::PARTIAL_EOF => Some(RepeatedStreamStop::PartialEof),
            line::OVERLONG => Some(RepeatedStreamStop::Overflow),
            line::READ_ERROR => Some(RepeatedStreamStop::ReadError),
            line::LF if self.source_stop => Some(RepeatedStreamStop::ApplicationStop),
            line::LF if self.attempts + 1 == LINES => Some(RepeatedStreamStop::LineLimit),
            line::LF => None,
            _ => return Err(err("unknown completed original line kind")),
        };
        Ok(Commit {
            state: self.next,
            committed: true,
            stop,
            delivered: self.delivered,
        })
    }
}
#[derive(Debug, Eq, PartialEq)]
#[cfg(test)]
pub(super) struct Commit {
    pub(super) state: Vec<u64>,
    pub(super) committed: bool,
    pub(super) stop: Option<RepeatedStreamStop>,
    pub(super) delivered: usize,
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    const ONE: &str = r#"
struct State{count:u8}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16 && kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    return new Step{next:new State{count},report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    const EIGHT: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let mut next=s; next.count=count;next.flag=!s.flag;
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    fn proof(text: &str) -> VerifiedStreamTransition {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(text).unwrap(),
        }];
        verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_original_nominal_state_and_observer_outgoing_layout() {
        for (source, n) in [(ONE, 1), (EIGHT, 8)] {
            let proof = proof(source);
            let plan = prepare(&proof).unwrap();
            assert!(std::ptr::eq(plan.proof, &proof));
            assert_eq!(plan.frame.report.start, plan.frame.stages.end());
            assert_eq!(plan.frame.attempts.start, plan.frame.report.end());
            assert!(plan.frame.attempts.end() <= plan.frame.layout.frame_bytes() as usize);
            assert!(std::ptr::eq(plan.state_type, plan.abi.entries().state_ty));
            assert!(std::ptr::eq(
                plan.result_type,
                plan.abi.entries().transition_ty
            ));
            assert_eq!(plan.state.len(), n);
            let f = &plan.frame;
            assert_eq!(f.slot_size as usize, (2 * n + 5) * 8);
            assert_eq!(f.slot_offset, 0);
            assert_eq!(f.outgoing.words, if n == 1 { 0 } else { 8 });
            assert_eq!(
                f.layout.frame_bytes() as usize,
                f.frame_size as usize + f.outgoing.words * 8
            );
            assert_eq!(f.committed.start, f.outgoing.end());
            assert_eq!(f.committed.end(), f.proposal.start);
            assert_eq!(f.proposal.end(), f.line.start);
            assert!(f.proposal.word(n + 5).is_err());
            assert_ne!(
                f.slot(f.committed.start).unwrap(),
                f.slot(f.proposal.start).unwrap()
            );
            assert_eq!(plan.helpers[0].role, Role::Init);
            assert_eq!(plan.helpers[0].symbol, "rable_fn_0");
            assert!(std::ptr::eq(plan.helpers[0].body, plan.abi.entries().init));
            assert_eq!(plan.helpers[0].source_index, plan.abi.init_index());
            assert_eq!(plan.helpers[0].result, f.committed);
            assert_eq!(plan.helpers[1].role, Role::Step);
            assert_eq!(plan.helpers[1].symbol, "rable_fn_1");
            assert_eq!(plan.helpers[1].result, f.proposal);
            assert_eq!(plan.helpers[1].args.len(), n + 5);
            if n == 8 {
                assert_eq!(
                    plan.helpers[1].args[12].1,
                    Transport::Stack {
                        caller: 48,
                        callee: 64
                    }
                );
            }
            assert_eq!((plan.read_sites, plan.write_sites), (17, 16));
            assert_eq!(plan.local_symbols[0].1, "rable_fn_0");
            assert_eq!(plan.local_symbols[1].1, "rable_fn_1");
            assert!(plan.require_own_companion().is_err());
        }
    }
    #[test]
    fn rollback_and_transport_precedence_full_status_separation() {
        let proof = proof(ONE);
        let p = prepare(&proof).unwrap();
        assert!(initial(&p, 0, &[7]).is_ok());
        assert!(initial(&p, 0, &[256]).is_err());
        assert!(initial(&p, 1, &[7]).is_err());
        assert_eq!(
            empty_eof([0, 0, 0, line::EMPTY_EOF.into()]).unwrap(),
            Some(RepeatedStreamStop::EmptyEof)
        );
        assert!(
            Pending::begin(
                &p,
                &[7],
                0,
                [0, 0, 0, line::EMPTY_EOF.into()],
                0,
                &[8, 0, 0, 0, 255, 1]
            )
            .is_err()
        );
        // The following fresh words exercise only boundary protocol,
        // not an assertion about a particular compiled source result.
        let mut pending = Pending::begin(
            &p,
            &[7],
            0,
            [0x6261, 0, 2, line::LF.into()],
            0,
            &[8, 0x6261, 0, 2, 255, 1],
        )
        .unwrap();
        assert_eq!(pending.status, 255);
        assert_eq!(pending.next_byte(), Some(97));
        let mut bad = Pending::begin(
            &p,
            &[7],
            0,
            [0x6261, 0, 2, line::LF.into()],
            0,
            &[8, 0x6261, 0, 2, 255, 1],
        )
        .unwrap();
        assert!(bad.reply(98, 0).is_err());
        assert!(bad.finish().is_err());
        let mut bad = Pending::begin(
            &p,
            &[7],
            0,
            [0x6261, 0, 2, line::LF.into()],
            0,
            &[8, 0x6261, 0, 2, 255, 1],
        )
        .unwrap();
        assert!(bad.reply(97, 2).is_err());
        assert!(bad.reply(97, 0).is_err());
        assert!(bad.finish().is_err());
        pending.reply(97, 0).unwrap();
        pending.reply(98, u64::MAX).unwrap();
        assert_eq!(pending.next_byte(), None);
        assert_eq!(
            pending.finish().unwrap(),
            Commit {
                state: vec![7],
                committed: false,
                stop: Some(RepeatedStreamStop::WriteFailure),
                delivered: 1
            }
        );
        for (kind, used, stop, attempts, expected) in [
            (line::LF, 0, 0, 0, None),
            (
                line::LF,
                0,
                1,
                31,
                Some(RepeatedStreamStop::ApplicationStop),
            ),
            (line::LF, 0, 0, 31, Some(RepeatedStreamStop::LineLimit)),
            (
                line::PARTIAL_EOF,
                1,
                1,
                31,
                Some(RepeatedStreamStop::PartialEof),
            ),
            (
                line::OVERLONG,
                16,
                1,
                31,
                Some(RepeatedStreamStop::Overflow),
            ),
            (
                line::READ_ERROR,
                0,
                1,
                31,
                Some(RepeatedStreamStop::ReadError),
            ),
        ] {
            let fresh = [8, 0, 0, 0, 255, stop];
            let t = Pending::begin(&p, &[7], attempts, [0, 0, used, u64::from(kind)], 0, &fresh)
                .unwrap();
            assert_eq!(
                t.finish().unwrap(),
                Commit {
                    state: vec![8],
                    committed: true,
                    stop: expected,
                    delivered: 0
                }
            );
        }
        let incomplete =
            Pending::begin(&p, &[7], 0, [0, 0, 0, 0], 0, &[8, 0, 0, 1, 255, 0]).unwrap();
        assert!(incomplete.finish().is_err());
    }
}

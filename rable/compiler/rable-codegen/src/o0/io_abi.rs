//! Source-only checked caller ABI for existing byte, line and fixed-prefix
//! I/O profiles. These are original proof-bound transport/staging plans,
//! not new I/O authorities. No runtime, relocation, publication or host code.
#[cfg(any(test, feature = "own-o0-line-model"))]
use super::asm::FrameLayout;
#[cfg(any(test, feature = "own-o0-prefix-model"))]
use super::file_prefix_lower::{PrefixPlan, Tail};
use super::{
    asm::{Register, StackSlot},
    word_width::WordKind,
};
#[cfg(test)]
use super::{
    byte_stdio_lower::{ByteStdioPlan, EffectSite},
    file_prefix_lower::{self as prefix, Action, ReadRole, ReadyBinding},
};
#[cfg(any(test, feature = "own-o0-line-report-model"))]
use rable_logic::LineReportStatusProof;
#[cfg(any(test, feature = "own-o0-line-model"))]
use rable_logic::{LineExitProof, REPORT_WRITE_FAILED, VerifiedProgram};
#[cfg(any(test, feature = "own-o0-line-model"))]
use rable_mir::pure_line_io as line;
use rable_mir::{Function, Ty};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 I/O ABI: {why}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SourceWord {
    #[cfg(any(test, feature = "own-o0-prefix-model"))]
    Local(usize),
    #[cfg(any(test, feature = "own-o0-line-model"))]
    LineLane(usize),
    #[cfg(any(test, feature = "own-o0-line-model"))]
    Literal(u64),
}
#[cfg(any(test, feature = "own-o0-prefix-model"))]
impl SourceWord {
    pub(super) fn local(self) -> R<usize> {
        match self {
            Self::Local(id) => Ok(id),
            #[cfg(any(test, feature = "own-o0-line-model"))]
            _ => Err(err("prefix arg source differs")),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Argument {
    pub(super) position: usize,
    pub(super) formal: usize,
    pub(super) kind: WordKind,
    pub(super) origin: SourceWord,
    pub(super) stage: StackSlot,
    pub(super) register: Register,
}
#[derive(Debug)]
pub(super) struct CallAbi<'p> {
    pub(super) selected: usize,
    pub(super) body: &'p Function,
    pub(super) args: Vec<Argument>,
    pub(super) result: WordKind,
    pub(super) result_max: u64,
    #[cfg(any(test, feature = "own-o0-line-model"))]
    prefix_limit: Option<u64>,
    #[cfg(any(test, feature = "own-o0-line-model"))]
    line_tuple: bool,
}
#[cfg(any(test, feature = "own-o0-line-model"))]
impl CallAbi<'_> {
    /// All source operands are staged before installing any ABI register.
    /// No high bits are repaired. Both full result words are checked before
    /// either source result publication or subsequent I/O.
    pub(super) fn check_args(&self, words: &[u64]) -> R<()> {
        if words.len() != self.args.len()
            || self.args.iter().zip(words).any(|(a, &w)| {
                !a.kind.canonical(w) || matches!(a.origin, SourceWord::Literal(n) if n != w)
            })
        {
            return Err(err("noncanonical or unordered staged input"));
        }
        if self.prefix_limit.is_some_and(|limit| words[2] > limit) {
            return Err(err("conditional prefix input exceeds limit"));
        }
        if self.line_tuple {
            check_line_tuple([words[0], words[1], words[2], words[3]])?;
        }
        Ok(())
    }
    pub(super) fn check_result(&self, status: u64, value: u64) -> R<u64> {
        if status != 0 || !self.result.canonical(value) || value > self.result_max {
            return Err(err("full checked callback result differs"));
        }
        Ok(value)
    }
}
fn call_abi<'p>(
    body: &'p Function,
    selected: usize,
    formals: &[Ty],
    result: Ty,
    result_max: u64,
    sources: &[(SourceWord, StackSlot)],
) -> R<CallAbi<'p>> {
    if !body.verified
        || !body.total
        || body.ret != result
        || body.params.len() != formals.len()
        || formals.len() != sources.len()
        || sources.len() > 6
        || body.params.iter().copied().collect::<BTreeSet<_>>().len() != sources.len()
    {
        return Err(err("original selected body signature mismatch"));
    }
    let mut args = Vec::new();
    for (position, ((ty, &(origin, stage)), &formal)) in
        formals.iter().zip(sources).zip(&body.params).enumerate()
    {
        if body
            .locals
            .get(formal)
            .is_none_or(|l| l.ty != *ty || l.mutable)
            || args.iter().any(|a: &Argument| a.stage == stage)
        {
            return Err(err("original formal or disjoint stage differs"));
        }
        args.push(Argument {
            position,
            formal,
            origin,
            stage,
            kind: WordKind::from_ty(ty).map_err(|why| format!("{why:?}"))?,
            register: Register::sysv_argument(position).map_err(|why| format!("{why:?}"))?,
        });
    }
    Ok(CallAbi {
        selected,
        body,
        args,
        result: WordKind::from_ty(&result).map_err(|why| format!("{why:?}"))?,
        result_max,
        #[cfg(any(test, feature = "own-o0-line-model"))]
        prefix_limit: None,
        #[cfg(any(test, feature = "own-o0-line-model"))]
        line_tuple: false,
    })
}

#[cfg(test)]
pub(super) fn byte_callback<'p>(plan: &ByteStdioPlan<'p>) -> R<CallAbi<'p>> {
    let cb = plan.callback();
    let callbacks = plan
        .effects()
        .iter()
        .filter_map(|s| match *s {
            EffectSite::Callback { input, helper, .. } => Some((input, helper)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(input, selected)] = callbacks.as_slice() else {
        return Err(err("exact byte callback site absent"));
    };
    if *selected != cb.selected()
        || !std::ptr::eq(
            cb.proof()
                .program()
                .functions
                .get(*selected)
                .ok_or_else(|| err("selected index"))?,
            cb.function(),
        )
        || plan.role(*input)? == plan.scratch()
        || !plan.layout().frame_bytes().is_multiple_of(16)
    {
        return Err(err("selected byte identity/staging differs"));
    }
    call_abi(
        cb.function(),
        *selected,
        &[Ty::U8],
        Ty::U8,
        255,
        &[(SourceWord::Local(*input), plan.scratch())],
    )
}

/// The private conditional prefix wrapper is not a VerifiedProgram or a
/// freely selectable ordinary object. Keep its exact conditional proof.
#[cfg(any(test, feature = "own-o0-prefix-model"))]
pub(super) fn prefix_callback<'p>(plan: &PrefixPlan<'p>) -> R<CallAbi<'p>> {
    let ready = plan
        .blocks()
        .get(plan.source().cutpoints.ready)
        .ok_or_else(|| err("Ready absent"))?;
    let Tail::Ready(binding) = ready.tail else {
        return Err(err("Ready tail differs"));
    };
    let cb = plan.callback();
    if binding.wrapper != cb.wrapper_index()
        || binding.limit != cb.limit()
        || !std::ptr::eq(
            cb.entries().wrapper,
            &cb.program().functions[binding.wrapper],
        )
        || !plan.layout().frame_bytes().is_multiple_of(16)
    {
        return Err(err("original conditional wrapper/extent differs"));
    }
    let sources = [binding.copy.lo, binding.copy.hi, binding.copy.used]
        .into_iter()
        .enumerate()
        .map(|(i, id)| {
            let stage = plan.scratch(i)?;
            if plan.role(id)? == stage {
                return Err(err("prefix source/stage overlap"));
            }
            Ok((SourceWord::Local(id), stage))
        })
        .collect::<R<Vec<_>>>()?;
    let abi = call_abi(
        cb.entries().wrapper,
        binding.wrapper,
        &[Ty::U64, Ty::U64, Ty::U64],
        Ty::U8,
        u64::from(rable_mir::pure_prefix_continuation::MAX_APPLICATION_STATUS),
        &sources,
    )?;
    #[cfg(any(test, feature = "own-o0-line-model"))]
    let abi = CallAbi {
        prefix_limit: Some(binding.limit),
        ..abi
    };
    Ok(abi)
}

/// Complete Ready predicate on actual frame words. These are observations
/// from the original role slots, not a reconstruction of bytes from proof.
#[cfg(test)]
pub(super) fn check_ready(binding: ReadyBinding, roles: &[u64]) -> R<[u64; 3]> {
    let get = |id| {
        roles
            .get(id)
            .copied()
            .ok_or_else(|| err("Ready role absent"))
    };
    for id in binding.require_zero {
        if get(id)? != 0 {
            return Err(err("Ready with live resource or primary error"));
        }
    }
    for id in binding.require_true {
        if get(id)? != 1 {
            return Err(err("Ready without exact EOF/close/flag"));
        }
    }
    let words = [
        get(binding.copy.lo)?,
        get(binding.copy.hi)?,
        get(binding.copy.used)?,
    ];
    if words[2] != get(binding.exact_used)? || words[2] > binding.limit {
        return Err(err("Ready extent not actual acquired total"));
    }
    Ok(words)
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BufferObservation {
    pub(super) token: u64,
    pub(super) cap: u64,
    pub(super) len: u64,
}
#[cfg(test)]
impl BufferObservation {
    pub(super) fn exact(self, cap: u64, len: u64) -> bool {
        self.cap == cap
            && self.len == len
            && len <= cap
            && if cap == 0 {
                self.token == 0
            } else {
                (1..=i64::MAX as u64).contains(&self.token)
            }
    }
}
#[cfg(test)]
pub(super) fn live_file(token: u64) -> bool {
    token > i64::MIN as u64
}
/// Read-into uses actual append-at-end behavior of the existing runtime.
/// No synthetic push, raw pointer, descriptor substitution or growth.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ReadGuard {
    file: u64,
    owner: BufferObservation,
    peer: BufferObservation,
    requested: u64,
}
#[cfg(test)]
impl ReadGuard {
    pub(super) fn before(
        plan: &PrefixPlan<'_>,
        block: usize,
        ordinal: usize,
        roles: &[u64],
        owner: BufferObservation,
        peer: BufferObservation,
    ) -> R<Self> {
        let b = plan
            .blocks()
            .get(block)
            .ok_or_else(|| err("read block absent"))?;
        let instruction = b
            .instructions
            .get(ordinal)
            .ok_or_else(|| err("read source site absent"))?;
        if b.id != block
            || instruction.ordinal != ordinal
            || !std::ptr::eq(
                instruction.source,
                &plan.source().blocks[block].ops[ordinal],
            )
        {
            return Err(err("read source site identity differs"));
        }
        let action = instruction.action;
        let Action::ReadInto {
            role,
            file,
            owner: owner_id,
            peer: peer_id,
            requested,
            total,
            limit,
            ..
        } = action
        else {
            return Err(err("not exact read action"));
        };
        use rable_mir::byte_buffer::Operand;
        let get = |id| {
            roles
                .get(id)
                .copied()
                .ok_or_else(|| err("read role absent"))
        };
        let file = get(file)?;
        let total = get(total)?;
        let requested = match requested {
            Operand::Local(id) => get(id)?,
            Operand::U64(n) => n,
            _ => return Err(err("read request type")),
        };
        if !live_file(file)
            || total > limit
            || owner.token == peer.token
            || owner.token != get(owner_id)?
            || peer.token != get(peer_id)?
        {
            return Err(err("read original descriptor/owner identity differs"));
        }
        let valid = match role {
            ReadRole::MainRemaining => {
                total < limit
                    && requested == limit - total
                    && owner.exact(limit, total)
                    && peer.exact(1, 0)
            }
            ReadRole::DistinctProbe => {
                total == limit && requested == 1 && owner.exact(1, 0) && peer.exact(limit, total)
            }
        };
        if !valid {
            return Err(err("read request/initial buffer extent differs"));
        }
        Ok(Self {
            file,
            owner,
            peer,
            requested,
        })
    }
    pub(super) fn args(self) -> [u64; 3] {
        [self.file, self.owner.token, self.requested]
    }
    /// Actual current owner/peer metadata must match *after* runtime call
    /// before writing either source actual-count or status.
    pub(super) fn after(
        self,
        raw: u64,
        owner: BufferObservation,
        peer: BufferObservation,
    ) -> R<(u64, u8)> {
        let (actual, status) = prefix::decode_read(raw, self.requested)?;
        let next = self
            .owner
            .len
            .checked_add(actual)
            .ok_or_else(|| err("read extent overflow"))?;
        if owner.token != self.owner.token
            || !owner.exact(self.owner.cap, next)
            || peer != self.peer
        {
            return Err(err("read mutated unexpected owner/peer extent"));
        }
        Ok((actual, status))
    }
}
#[cfg(test)]
pub(super) fn close_file(before: u64, raw: u64, after: u64) -> R<bool> {
    if !live_file(before) || after != 0 {
        return Err(err("consuming close did not clear exact descriptor"));
    }
    prefix::decode_close(raw)
}

#[cfg(any(test, feature = "own-o0-line-model"))]
#[derive(Clone, Copy, Debug)]
pub(super) enum LineProfile<'p> {
    Exit(&'p LineExitProof),
    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    Report(&'p LineReportStatusProof),
}
#[cfg(any(test, feature = "own-o0-line-model"))]
#[derive(Debug)]
pub(super) struct LineAbi<'p> {
    pub(super) proof: LineProfile<'p>,
    pub(super) ordinary: &'p VerifiedProgram,
    pub(super) layout: FrameLayout,
    pub(super) calls: Vec<CallAbi<'p>>,
    pub(super) read_stages: u8,
    pub(super) write_stages: u8,
}
/// Exact existing normalized graph entry: immutable completed four-word
/// line tuple, selector if report, Boolean inspection before every value.
#[cfg(any(test, feature = "own-o0-line-model"))]
pub(super) fn plan_line<'p>(proof: LineProfile<'p>) -> R<LineAbi<'p>> {
    let (ordinary, report) = match proof {
        LineProfile::Exit(p) => (p.checked_ordinary()?, false),
        #[cfg(any(test, feature = "own-o0-line-report-model"))]
        LineProfile::Report(p) => (p.checked_ordinary()?, true),
    };
    let entry = rable_mir::freestanding_scalar_entry(ordinary.program(), "main")?;
    let selected = ordinary
        .program()
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, entry))
        .ok_or_else(|| err("line original entry absent"))?;
    if line::CAPACITY != 16 || line::MAX_READS != 17 {
        return Err(err("line profile bounds differ"));
    }
    // Four stable observed input words, separate input staging words and
    // four report result words. Never hold live data only in volatile regs.
    let arity = if report { 6 } else { 5 };
    let layout = FrameLayout::new(4 + arity + 4).map_err(|why| format!("{why:?}"))?;
    let mut types = vec![Ty::U64, Ty::U64, Ty::U64, Ty::U8];
    if report {
        types.push(Ty::U8);
    }
    types.push(Ty::Bool);
    let mut calls = Vec::new();
    for selector in 0..if report { 4 } else { 1 } {
        for inspect in [true, false] {
            let mut origins = (0..4).map(SourceWord::LineLane).collect::<Vec<_>>();
            if report {
                origins.push(SourceWord::Literal(selector));
            }
            origins.push(SourceWord::Literal(u64::from(inspect)));
            let args = origins
                .into_iter()
                .enumerate()
                .map(|(i, origin)| {
                    Ok((
                        origin,
                        layout.slot(4 + i).map_err(|why| format!("{why:?}"))?,
                    ))
                })
                .collect::<R<Vec<_>>>()?;
            let max = if inspect {
                1
            } else if !report {
                255
            } else if selector == 2 {
                16
            } else if selector == 3 {
                u64::from(REPORT_WRITE_FAILED) - 1
            } else {
                u64::MAX
            };
            let mut abi = call_abi(entry, selected, &types, Ty::U64, max, &args)?;
            abi.line_tuple = true;
            calls.push(abi);
        }
    }
    Ok(LineAbi {
        proof,
        ordinary,
        layout,
        calls,
        read_stages: 17,
        write_stages: if report { 16 } else { 0 },
    })
}

#[cfg(any(test, feature = "own-o0-line-model"))]
pub(super) fn checked_query(call: &CallAbi<'_>, status: u64, value: u64) -> R<()> {
    if call
        .args
        .last()
        .is_none_or(|a| a.origin != SourceWord::Literal(1))
        || call.check_result(status, value)? != 1
    {
        return Err(err("domain inspection failed; no value call"));
    }
    Ok(())
}
/// Completed framing words come from actual reads; each active octet
/// occupies its original position, and inactive suffix is zero.
#[cfg(any(test, feature = "own-o0-line-model"))]
pub(super) fn check_line_tuple(words: [u64; 4]) -> R<()> {
    let [lo, hi, used, kind] = words;
    if used > 16
        || kind > u64::from(line::READ_ERROR)
        || (kind == u64::from(line::EMPTY_EOF) && used != 0)
        || (kind == u64::from(line::PARTIAL_EOF) && used == 0)
        || (kind == u64::from(line::OVERLONG) && used != 16)
    {
        return Err(err("line terminal extent/category differs"));
    }
    let bytes = lo
        .to_le_bytes()
        .into_iter()
        .chain(hi.to_le_bytes())
        .collect::<Vec<_>>();
    if bytes[..used as usize].contains(&10) || bytes[used as usize..].iter().any(|b| *b != 0) {
        return Err(err("line tuple not exact initialized non-LF prefix"));
    }
    Ok(())
}
/// A successful report write uses exactly the active extent; a failed write
/// is terminal and never authorizes emitting later bytes. This returns the
/// next selected byte and leaves scheduling to the existing model/caller.
#[cfg(any(test, feature = "own-o0-line-report-model"))]
pub(super) fn report_byte(words: [u64; 4], offset: usize) -> R<Option<u8>> {
    let [lo, hi, extent, status] = words;
    if extent > 16 || status >= u64::from(REPORT_WRITE_FAILED) || offset > extent as usize {
        return Err(err("report typed extent/status/offset differs"));
    }
    Ok(if offset == extent as usize {
        None
    } else if offset < 8 {
        Some(lo.to_le_bytes()[offset])
    } else {
        Some(hi.to_le_bytes()[offset - 8])
    })
}

#[cfg(test)]
mod tests {
    use super::super::{byte_stdio_lower::plan_byte_stdio, file_prefix_lower::plan_file_prefix};
    use super::*;
    use rable_logic::{
        file_prefix_composite::verify_file_prefix_composite, prove_line_exit,
        prove_line_report_status, verify_pure_byte_io, verify_pure_line_io,
        verify_pure_line_output,
    };
    use rable_mir::{RawModuleUnit, file_prefix_composite::check_file_prefix_composite_source};
    #[test]
    fn exact_byte_stage_and_full_word_pair() {
        let source = include_str!("../../../../examples/pure-byte-stdio/main.rb");
        let body =
            rable_mir::pure_byte_io::lower_source(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = verify_pure_byte_io(&body).unwrap();
        let plan = plan_byte_stdio(&proof).unwrap();
        let abi = byte_callback(&plan).unwrap();
        assert_eq!(abi.selected, plan.callback().selected());
        assert!(std::ptr::eq(abi.body, plan.callback().function()));
        assert_eq!(abi.args[0].formal, abi.body.params[0]);
        assert_eq!(abi.args[0].register, Register::Rdi);
        assert_eq!(abi.args[0].stage, plan.scratch());
        assert!(abi.check_args(&[255]).is_ok());
        assert!(abi.check_args(&[256]).is_err());
        assert!(abi.check_args(&[1, 2]).is_err());
        assert_eq!(abi.check_result(0, 0).unwrap(), 0);
        assert!(abi.check_result(0, 256).is_err());
        assert!(abi.check_result(1, 0).is_err());
    }
    #[test]
    fn prefix_identity_and_partial_read_after_exact_cleanup() {
        let a = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt"
        );
        let b = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt"
        );
        let original =
            check_file_prefix_composite_source(&rable_syntax::parse(&format!("{a}\n{b}")).unwrap())
                .unwrap();
        let proof = verify_file_prefix_composite(&original).unwrap();
        let plan = plan_file_prefix(&proof).unwrap();
        let abi = prefix_callback(&plan).unwrap();
        assert_eq!(abi.selected, plan.callback().wrapper_index());
        assert!(std::ptr::eq(abi.body, plan.callback().entries().wrapper));
        let p = plan.source();
        let mut roles = vec![0; p.locals.len()];
        let Tail::Ready(binding) = plan.blocks()[p.cutpoints.ready].tail else {
            panic!("Ready")
        };
        for id in binding.require_true {
            roles[id] = 1;
        }
        roles[binding.exact_used] = 3;
        roles[binding.copy.used] = 3;
        roles[binding.copy.lo] = 0x030201;
        assert_eq!(check_ready(binding, &roles).unwrap(), [0x030201, 0, 3]);
        assert!(abi.check_args(&[0x030201, 0, 3]).is_ok());
        assert!(abi.check_args(&[0, 0, 17]).is_err());
        assert!(abi.check_result(0, 128).is_err());
        roles[p.ids.file] = (i64::MIN as u64) + 1;
        assert!(check_ready(binding, &roles).is_err());
        roles[p.ids.main] = 17;
        roles[p.ids.probe] = 18;
        roles[p.ids.total] = 3;
        roles[p.ids.requested] = 13;
        let instruction = plan.blocks()[p.cutpoints.acquisition.read]
            .instructions
            .iter()
            .find(|i| matches!(i.action, Action::ReadInto { .. }))
            .unwrap();
        let owner = BufferObservation {
            token: 17,
            cap: 16,
            len: 3,
        };
        let peer = BufferObservation {
            token: 18,
            cap: 1,
            len: 0,
        };
        let guard = ReadGuard::before(
            &plan,
            p.cutpoints.acquisition.read,
            instruction.ordinal,
            &roles,
            owner,
            peer,
        )
        .unwrap();
        assert_eq!(guard.args(), [roles[p.ids.file], 17, 13]);
        assert!(ReadGuard::before(&plan, usize::MAX, 0, &roles, owner, peer).is_err());
        assert_eq!(
            guard
                .after(2, BufferObservation { len: 5, ..owner }, peer)
                .unwrap(),
            (2, 0)
        );
        assert_eq!(guard.after(0, owner, peer).unwrap(), (0, 1));
        assert_eq!(guard.after((-10i64) as u64, owner, peer).unwrap(), (0, 2));
        assert!(guard.after(14, owner, peer).is_err());
        assert!(guard.after(2, owner, peer).is_err());
        assert!(
            guard
                .after(0, owner, BufferObservation { len: 1, ..peer })
                .is_err()
        );
        assert!(close_file(roles[p.ids.file], 0, 0).unwrap());
        assert!(!close_file(roles[p.ids.file], (-10i64) as u64, 0).unwrap());
        assert!(close_file(roles[p.ids.file], 0, roles[p.ids.file]).is_err());
        assert!(!live_file(i64::MIN as u64));
    }
    fn unit(source: &str) -> Vec<RawModuleUnit> {
        vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }]
    }
    #[test]
    fn line_proof_exact_query_value_staging_and_report_extent() {
        let root = "#[verified] fn main()->u64 effects[Io] ensures{result<=255} { let mut a:u64=0; let mut b:u64=0; let mut c:u64=0; let k:u8=io_read_line16(&mut a,&mut b,&mut c); return 42; }";
        let source = rable_mir::pure_line_io::lower_project(unit(root)).unwrap();
        let proof = prove_line_exit(verify_pure_line_io(&source).unwrap()).unwrap();
        let abi = plan_line(LineProfile::Exit(&proof)).unwrap();
        assert!(matches!(abi.proof,LineProfile::Exit(p) if std::ptr::eq(p,&proof)));
        assert!(std::ptr::eq(
            abi.ordinary,
            proof.checked_ordinary().unwrap()
        ));
        assert_eq!(
            (abi.read_stages, abi.write_stages, abi.calls.len()),
            (17, 0, 2)
        );
        assert!(abi.layout.frame_bytes().is_multiple_of(16));
        assert_eq!(abi.calls[0].args[4].register, Register::R8);
        assert!(checked_query(&abi.calls[0], 0, 1).is_ok());
        assert!(checked_query(&abi.calls[0], 0, 0).is_err());
        assert!(checked_query(&abi.calls[1], 0, 1).is_err());
        assert_eq!(abi.calls[1].check_result(0, 42).unwrap(), 42);
        assert!(abi.calls[1].check_result(0, 256).is_err());
        let root = "struct Output {lo:u64, hi:u64, used:u64, status:u8} #[verified] fn main()->Output effects[Io] ensures{true} { let mut a:u64=0; let mut b:u64=0; let mut c:u64=0; let k:u8=io_read_line16(&mut a,&mut b,&mut c); return new Output {lo:a,hi:b,used:c,status:0}; }";
        let source = rable_mir::pure_line_output::lower_project(unit(root)).unwrap();
        let proof = prove_line_report_status(verify_pure_line_output(&source).unwrap()).unwrap();
        let abi = plan_line(LineProfile::Report(&proof)).unwrap();
        assert!(matches!(abi.proof,LineProfile::Report(p) if std::ptr::eq(p,&proof)));
        assert_eq!(
            (abi.read_stages, abi.write_stages, abi.calls.len()),
            (17, 16, 8)
        );
        for (i, pair) in abi.calls.as_chunks::<2>().0.iter().enumerate() {
            assert_eq!(pair[0].args[4].origin, SourceWord::Literal(i as u64));
            assert_eq!(pair[0].args[5].register, Register::R9);
            assert!(checked_query(&pair[0], 0, 1).is_ok());
            assert_eq!(pair[1].args[5].origin, SourceWord::Literal(0));
        }
        assert!(abi.calls[5].check_result(0, 17).is_err());
        assert!(abi.calls[7].check_result(0, 255).is_err());
        assert!(check_line_tuple([0x6261, 0, 2, u64::from(line::LF)]).is_ok());
        assert!(check_line_tuple([0x0a61, 0, 2, u64::from(line::LF)]).is_err());
        assert!(check_line_tuple([0x6261, 0, 1, u64::from(line::LF)]).is_err());
        assert_eq!(report_byte([0x6261, 0, 2, 0], 1).unwrap(), Some(98));
        assert_eq!(report_byte([0x6261, 0, 2, 0], 2).unwrap(), None);
        assert!(report_byte([0, 0, 17, 0], 0).is_err());
    }
}

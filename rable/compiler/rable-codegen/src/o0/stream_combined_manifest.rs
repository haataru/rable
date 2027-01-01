//! Exact original repeated Stream13 unlinked combined-text manifest.
//! Both caller and companion are rederived from the same sealed source.
//! No caller-supplied body/ELF, object serialization, linking, model success,
//! or executable admission. Original local observer names remain intact.
use super::{
    fold_aggregate_emit::{self as companion, FrameEmission, StreamEmission},
    stream_callback_plan as sc,
    stream_link_plan::{self as caller, CALLER, Plan, READ, WRITE},
    stream_report_emit,
};
use rable_logic::VerifiedStreamTransition;
use rable_mir::Statement;
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private repeated Stream13 combined manifest: {reason}")
}
const MAX_TEXT: usize = 1024 * 1024;
const MAX_CALLS: usize = 4096;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Identity {
    Caller,
    Local(sc::Identity),
    Read,
    Write,
}
impl Identity {
    fn name(self) -> String {
        match self {
            Self::Caller => CALLER.to_owned(),
            Self::Local(id) => id.symbol(),
            Self::Read => READ.to_owned(),
            Self::Write => WRITE.to_owned(),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Binding {
    /// Exact existing x86 watcher needs ELF symbol info=2.
    LocalFunction,
    GlobalCaller,
    RuntimeImport,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Symbol {
    pub(super) identity: Identity,
    pub(super) name: String,
    pub(super) binding: Binding,
    pub(super) offset: Option<usize>,
    pub(super) bytes: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Site {
    Outer(stream_report_emit::Target),
    Inner {
        ordinal: usize,
        block: usize,
        statement: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Relocation {
    pub(super) owner: Identity,
    pub(super) target: Identity,
    pub(super) site: Site,
    pub(super) opcode_in_body: usize,
    /// Offset in the complete unlinked text for R_X86_64_PC32.
    pub(super) displacement: usize,
    pub(super) addend: i64,
}
#[derive(Debug)]
pub(super) struct Manifest<'p> {
    pub(super) original: Plan<'p>,
    pub(super) companion: StreamEmission<'p>,
    pub(super) text: Vec<u8>,
    pub(super) symbols: Vec<Symbol>,
    pub(super) relocations: Vec<Relocation>,
}
#[cfg(test)]
impl Manifest<'_> {
    /// Bytes/relocations are not an independent decoded-source gate. This
    /// stays unavailable until a combined object read-back, retained image,
    /// and exact nested Stream-specific observer all succeed.
    pub(super) fn require_linked_model(&self) -> R<()> {
        Err(err(
            "checked retained repeated Stream13 model companion unavailable",
        ))
    }
}
fn append(
    text: &mut Vec<u8>,
    symbols: &mut Vec<Symbol>,
    identity: Identity,
    binding: Binding,
    body: &[u8],
) -> R<usize> {
    if body.is_empty()
        || binding == Binding::RuntimeImport
        || symbols
            .iter()
            .any(|s| s.identity == identity || s.name == identity.name())
    {
        return Err(err("invalid or duplicate exact local text definition"));
    }
    let base = text
        .len()
        .checked_add(15)
        .map(|n| n & !15)
        .ok_or_else(|| err("text alignment arithmetic"))?;
    if base.checked_add(body.len()).is_none_or(|n| n > MAX_TEXT) {
        return Err(err("combined text extent exceeds existing backend bound"));
    }
    text.resize(base, 0x90);
    text.extend_from_slice(body);
    symbols.push(Symbol {
        identity,
        name: identity.name(),
        binding,
        offset: Some(base),
        bytes: body.len(),
    });
    Ok(base)
}
fn bind_scope(original: &Plan<'_>, c: &StreamEmission<'_>) -> R<()> {
    let retained = &c.plan.original;
    let n = original.callback.caller.abi.state_words();
    let step_words = n + 5;
    if !(1..=8).contains(&n)
        || original.observer.state_types.len() != n
        || original.callback.caller.state.len() != n
        || !std::ptr::eq(original.proof, retained.caller.proof)
        || !std::ptr::eq(
            original.callback.caller.abi.program(),
            retained.caller.abi.program(),
        )
        || original.callback.roots != retained.roots
        || original.callback.caller.local_symbols != retained.caller.local_symbols
        || original.callback.caller.state != retained.caller.state
        || !std::ptr::eq(
            original.callback.caller.state_type,
            retained.caller.state_type,
        )
        || !std::ptr::eq(
            original.callback.caller.result_type,
            retained.caller.result_type,
        )
        || original.callback.caller.frame.layout != retained.caller.frame.layout
        || original.callback.caller.frame.frame_size != retained.caller.frame.frame_size
        || original.callback.caller.frame.slot_size != retained.caller.frame.slot_size
        || original.callback.caller.frame.slot_offset != retained.caller.frame.slot_offset
        || original.callback.frames.keys().ne(retained.frames.keys())
        || original.callback.calls.len() != retained.calls.len()
        || retained.caller.abi.state_words() != n
        || retained.caller.abi.step_argument_words() != step_words
        || retained.caller.abi.step_result_words() != step_words
        || c.plan.abi.roots[0].wire_words != 1
        || c.plan.abi.roots[0].result_words.len() != n
        || c.plan.abi.roots[1].wire_words != step_words
        || c.plan.abi.roots[1].result_words.len() != step_words
        || c.plan.abi.chain_bytes > 32768
    {
        return Err(err(
            "companion detached from exact original caller/source ABI",
        ));
    }
    for (&id, f) in &original.callback.frames {
        let g = &retained.frames[&id];
        if f.identity != g.identity
            || !std::ptr::eq(f.source, g.source)
            || f.wire_words != g.wire_words
            || f.lanes != g.lanes
            || f.blocks.len() != g.blocks.len()
            || f.blocks.iter().zip(&g.blocks).any(|(a, b)| {
                a.id != b.id
                    || !std::ptr::eq(a.source, b.source)
                    || a.live != b.live
                    || a.successors != b.successors
                    || a.checks != b.checks
            })
            || f.guards.len() != g.guards.len()
            || f.guards
                .iter()
                .zip(&g.guards)
                .any(|(a, b)| !std::ptr::eq(a.source, b.source) || a.predicate != b.predicate)
        {
            return Err(err("exact companion original formal/guard/body differs"));
        }
    }
    for (a, b) in original.callback.calls.iter().zip(&retained.calls) {
        if a.caller != b.caller
            || a.callee != b.callee
            || a.block != b.block
            || a.statement != b.statement
            || a.live != b.live
            || a.destination != b.destination
            || !std::ptr::eq(a.source, b.source)
            || !std::ptr::eq(a.arguments, b.arguments)
            || !std::ptr::eq(a.requires, b.requires)
        {
            return Err(err("exact companion original call catalogue differs"));
        }
    }
    // Same physical root pointer/stage banks, source/transport words and
    // canonical kind: no independent companion can substitute another slot.
    for (i, root) in c.plan.abi.roots.iter().enumerate() {
        let h = &original.caller.plan.helpers[i];
        let f = &original.caller.plan.frame;
        let root_frame = c
            .plan
            .abi
            .frames
            .get(&root.identity.source)
            .ok_or_else(|| err("root frame missing"))?;
        let ingress = super::copy_call_abi::stack_packet::Ingress::from_frame(root_frame)?;
        if root.identity != original.callback.roots[i]
            || !std::ptr::eq(root.source, h.body)
            || root.caller_layout != f.layout
            || root.wire_words != h.args.len()
            || root.shape.ty() != &h.body.ret
            || root.result_base != f.slot(h.result.word(0)?)?
            || root.pointer_stage != f.slot(f.stages.word(0)?)?
            || root.result_words.len() != h.result.words
            || root.source_transfers.len() + 1 != h.args.len()
            || Some(root.pointer_home) != ingress.hidden_home
            || root.capture.len() != root.result_words.len()
            || root.stack_install != ingress.stack_ordinals
            || root.register_install != ingress.register_ordinals
            || root
                .source_transfers
                .iter()
                .map(|t| t.incoming.ordinal)
                .ne(1..h.args.len())
        {
            return Err(err("exact original root/caller hidden transport differs"));
        }
        for (i, &w) in root.result_words.iter().enumerate() {
            if w != f.slot(h.result.word(i)?)? || root.capture[i] != root_frame.result_capture(i)? {
                return Err(err("root result destination differs"));
            }
        }
        for t in &root.source_transfers {
            let ordinal = t.incoming.ordinal;
            if t.stage != f.slot(f.stages.word(ordinal)?)? || t.incoming != ingress.lane(ordinal)? {
                return Err(err("root actual stage differs"));
            }
            let (arg, wire) = h
                .args
                .get(ordinal)
                .ok_or_else(|| err("root argument ordinal absent"))?;
            use super::copy_call_abi::stream::SourceWord;
            use super::stream_report_abi::{Arg, Transport};
            let source_ok = match (*arg, t.source) {
                (Arg::State { lane, kind }, SourceWord::State { lane: actual })
                | (Arg::Line { lane, kind }, SourceWord::Line { lane: actual }) => {
                    lane == actual && kind == t.incoming.kind
                }
                _ => false,
            };
            let actual_wire = match *wire {
                Transport::Register(r) => {
                    t.outgoing.is_none()
                        && t.incoming.position
                            == super::copy_call_abi::WirePosition::Register(ordinal)
                        && super::asm::Register::sysv_argument(ordinal).ok() == Some(r)
                }
                Transport::Stack { caller, callee } => {
                    t.outgoing == Some(f.slot(f.outgoing.word(caller / 8)?)?)
                        && matches!(t.incoming.position,super::copy_call_abi::WirePosition::Stack{caller_rsp_offset,callee_rbp_offset} if caller_rsp_offset==caller&&callee_rbp_offset==callee)
                }
            };
            if !source_ok || !actual_wire {
                return Err(err("root nominal source/wire differs"));
            }
        }
    }
    Ok(())
}
fn bind_frame(
    original: &Plan<'_>,
    c: &StreamEmission<'_>,
    f: &FrameEmission<sc::Identity>,
    base: usize,
) -> R<Vec<Relocation>> {
    let id = f.identity;
    let source = original
        .callback
        .frames
        .get(&id.source)
        .ok_or_else(|| err("unknown emitted original source"))?;
    let body = c
        .plan
        .bodies
        .get(&id.source)
        .ok_or_else(|| err("missing retained original lowered body"))?;
    let frame = c
        .plan
        .abi
        .frames
        .get(&id.source)
        .ok_or_else(|| err("missing retained original frame"))?;
    let bytes = f.function.bytes();
    if id != source.identity
        || id != body.identity
        || f.function.identity().index() != id.source
        || !std::ptr::eq(source.source, body.source)
        || !std::ptr::eq(source.source, frame.source())
        || f.result != source.source.ret
        || f.contracts.identity != id
        || f.contracts.start != f.ingress.end
        || f.contracts.end > bytes.len()
        || f.blocks.len() != source.source.blocks.len()
        || f.blocks.iter().any(|&off| off >= bytes.len())
        || f.blocks.windows(2).any(|p| p[0] >= p[1])
    {
        return Err(err("actual companion frame/guard/body inventory differs"));
    }
    if f.contracts
        .guards
        .iter()
        .filter_map(|g| match g.kind {
            super::file_fold_contract_emit::GuardKind::Requires { index } => Some(index),
            _ => None,
        })
        .ne(0..source.guards.len())
    {
        return Err(err(
            "actual companion original requires guard order differs",
        ));
    }
    for g in &f.contracts.guards {
        if g.start < f.contracts.start
            || g.failure < g.start
            || g.failure.checked_add(6).is_none_or(|n| n > g.end)
            || g.end > f.contracts.end
        {
            return Err(err("actual companion contract byte extent differs"));
        }
    }
    let ingress = &c.plan.abi.ingress[&id.source];
    if f.ingress.formal_stores.len() != ingress.lanes.len()
        || f.ingress
            .formal_stores
            .iter()
            .zip(&ingress.lanes)
            .any(|((ordinal, slot, at), lane)| {
                *ordinal != lane.ordinal || *slot != lane.home || *at >= f.ingress.end
            })
        || f.stack_ingress
            .iter()
            .map(|l| l.ordinal)
            .ne(ingress.stack_ordinals.iter().copied())
        || f.ingress.hidden.is_some() != ingress.hidden_home.is_some()
    {
        return Err(err(
            "actual companion original ingress lane inventory differs",
        ));
    }
    let sites = original
        .callback
        .calls
        .iter()
        .enumerate()
        .filter(|(_, call)| call.caller == id && call.live)
        .collect::<Vec<_>>();
    if f.calls.len() != sites.len() || f.function.call_sites().len() != sites.len() {
        return Err(err("actual companion original live call inventory differs"));
    }
    let mut previous = 0;
    let mut relocs = vec![];
    for ((actual, raw), (ordinal, src)) in f.calls.iter().zip(f.function.call_sites()).zip(sites) {
        let s = &source.source.blocks[src.block].statements[src.statement];
        let Statement::Call {
            function,
            dest,
            args,
        } = s
        else {
            return Err(err("original live call no longer stored"));
        };
        let callee = original
            .callback
            .frames
            .get(&src.callee.source)
            .ok_or_else(|| err("original live callee absent"))?;
        if !std::ptr::eq(s, src.source)
            || *function != callee.source.name
            || *dest != src.destination
            || !std::ptr::eq(args.as_slice(), src.arguments)
            || actual.ordinal != ordinal
            || actual.callee != src.callee.source
            || raw.target.index() != src.callee.source
            || raw.opcode_offset != actual.opcode
            || raw.return_offset != actual.continuation
            || actual.opcode < previous
            || actual.continuation
                != actual
                    .opcode
                    .checked_add(5)
                    .ok_or_else(|| err("inner call extent overflow"))?
            || bytes.get(actual.opcode..actual.continuation) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err(
                "actual scoped companion call relocation/source differs",
            ));
        }
        relocs.push(Relocation {
            owner: Identity::Local(id),
            target: Identity::Local(src.callee),
            site: Site::Inner {
                ordinal,
                block: src.block,
                statement: src.statement,
            },
            opcode_in_body: actual.opcode,
            displacement: base
                .checked_add(actual.opcode + 1)
                .ok_or_else(|| err("inner relocation addition overflow"))?,
            addend: -4,
        });
        previous = actual.continuation;
    }
    Ok(relocs)
}
fn compose<'p>(original: Plan<'p>, companion: StreamEmission<'p>) -> R<Manifest<'p>> {
    bind_scope(&original, &companion)?;
    let mut frames = BTreeMap::new();
    for f in &companion.frames {
        if frames.insert(f.identity, f).is_some() {
            return Err(err("duplicate exact emitted companion identity"));
        }
    }
    if frames.len() != original.definitions.len() {
        return Err(err("missing or extra emitted local helper"));
    }
    let mut text = vec![];
    let mut symbols = vec![];
    let caller_base = append(
        &mut text,
        &mut symbols,
        Identity::Caller,
        Binding::GlobalCaller,
        &original.caller.bytes,
    )?;
    let mut relocations = vec![];
    for r in &original.relocations {
        let target = match r.source.target {
            stream_report_emit::Target::Init { source }
                if source == original.callback.roots[0].source =>
            {
                Identity::Local(original.callback.roots[0])
            }
            stream_report_emit::Target::Step { source }
                if source == original.callback.roots[1].source =>
            {
                Identity::Local(original.callback.roots[1])
            }
            stream_report_emit::Target::Read { .. } => Identity::Read,
            stream_report_emit::Target::Write { .. } => Identity::Write,
            _ => return Err(err("unknown outer original relocation target")),
        };
        if target.name() != r.symbol
            || r.local != matches!(target, Identity::Local(_))
            || r.addend != -4
            || r.displacement != r.source.opcode + 1
        {
            return Err(err("outer relocation manifest differs"));
        }
        relocations.push(Relocation {
            owner: Identity::Caller,
            target,
            site: Site::Outer(r.source.target),
            opcode_in_body: r.source.opcode,
            displacement: caller_base + r.displacement,
            addend: r.addend,
        });
    }
    for def in &original.definitions {
        let f = frames
            .get(&def.identity)
            .ok_or_else(|| err("unbound original emitted helper"))?;
        if !def.local
            || def.name != def.identity.symbol()
            || !std::ptr::eq(
                def.body,
                original.callback.frames[&def.identity.source].source,
            )
        {
            return Err(err("exact original definition binding differs"));
        }
        let base = append(
            &mut text,
            &mut symbols,
            Identity::Local(def.identity),
            Binding::LocalFunction,
            f.function.bytes(),
        )?;
        relocations.extend(bind_frame(&original, &companion, f, base)?);
    }
    for identity in [Identity::Read, Identity::Write] {
        symbols.push(Symbol {
            identity,
            name: identity.name(),
            binding: Binding::RuntimeImport,
            offset: None,
            bytes: 0,
        });
    }
    if relocations.len() > MAX_CALLS {
        return Err(err("combined relocation bound"));
    }
    let ids = symbols.iter().map(|s| s.identity).collect::<BTreeSet<_>>();
    if ids.len() != symbols.len() {
        return Err(err("combined duplicate symbol"));
    }
    let mut prev = None;
    for r in &relocations {
        let p = r
            .displacement
            .checked_sub(1)
            .ok_or_else(|| err("relocation lacks opcode"))?;
        if !ids.contains(&r.owner)
            || !ids.contains(&r.target)
            || r.addend != -4
            || prev.is_some_and(|end| p < end)
            || text.get(p..p + 5) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err(
                "combined actual ordered relocation/placeholder differs",
            ));
        }
        prev = Some(p + 5);
    }
    Ok(Manifest {
        original,
        companion,
        text,
        symbols,
        relocations,
    })
}
pub(super) fn prepare(proof: &VerifiedStreamTransition) -> R<Manifest<'_>> {
    compose(caller::prepare(proof)?, companion::emit_stream13(proof)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn ordinary_peer(a:u8)->u8 ensures{result==a}{return a;}
#[verified] #[total] fn rank()->u8 ensures{result==0}{let mut i:u8=2;while i>0 invariant{i<=2} decreases{i}{i=i-1;}return i;}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let a:[u8;2]=[rank(),0];
    return new Step{next:new State{count,tag:s.tag,small:s.small,medium:s.medium,wide:s.wide,mark:s.mark,top:s.top,flag:!s.flag},report:new Report{lo,hi,used},status:a[0],stop:kind==0&&used==1&&lo==88};
}
"#;
    fn proof() -> VerifiedStreamTransition {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_combined_stream13_local_functions_relocations_unlinked_only() {
        let proof = proof();
        let m = prepare(&proof).unwrap();
        assert!(m.require_linked_model().is_err());
        assert!(std::ptr::eq(m.original.proof, &proof));
        assert!(std::ptr::eq(m.companion.plan.original.caller.proof, &proof));
        assert_eq!(m.symbols[0].name, "rable_main");
        assert_eq!(m.symbols[0].binding, Binding::GlobalCaller);
        assert_eq!(m.symbols[0].offset, Some(0));
        assert_eq!(m.symbols[1].name, "rable_fn_0");
        assert_eq!(m.symbols[2].name, "rable_fn_1");
        assert_eq!(m.symbols.len(), m.original.definitions.len() + 3);
        assert_eq!(
            m.relocations.len(),
            35 + m
                .companion
                .frames
                .iter()
                .map(|f| f.calls.len())
                .sum::<usize>()
        );
        assert!(m.original.corpus.cases.len() >= 55);
        let mut end = 0;
        for symbol in &m.symbols {
            match symbol.identity {
                Identity::Caller => {
                    assert_eq!(&m.text[..symbol.bytes], &m.original.caller.bytes);
                    end = symbol.bytes;
                }
                Identity::Local(id) => {
                    assert_eq!(symbol.binding, Binding::LocalFunction);
                    let ptr = symbol.offset.unwrap();
                    assert!(ptr >= end && ptr.is_multiple_of(16));
                    assert_eq!(symbol.name, id.symbol());
                    let f = m
                        .companion
                        .frames
                        .iter()
                        .find(|f| f.identity == id)
                        .unwrap();
                    assert_eq!(&m.text[ptr..ptr + symbol.bytes], f.function.bytes());
                    end = ptr + symbol.bytes;
                }
                Identity::Read | Identity::Write => {
                    assert_eq!(symbol.binding, Binding::RuntimeImport);
                    assert_eq!((symbol.offset, symbol.bytes), (None, 0));
                }
            }
        }
        for r in &m.relocations {
            let owner = m.symbols.iter().find(|s| s.identity == r.owner).unwrap();
            assert_eq!(r.displacement, owner.offset.unwrap() + r.opcode_in_body + 1);
            assert_eq!(r.addend, -4);
            assert_eq!(
                &m.text[r.displacement - 1..r.displacement + 4],
                &[0xe8, 0, 0, 0, 0]
            );
            assert!(m.symbols.iter().any(|s| s.identity == r.target));
            if let Site::Inner { ordinal, .. } = r.site {
                let c = &m.original.callback.calls[ordinal];
                assert_eq!(
                    (r.owner, r.target),
                    (Identity::Local(c.caller), Identity::Local(c.callee))
                );
            }
        }
    }
    #[test]
    fn detached_or_mutated_exact_companion_manifest_fails_closed() {
        let a = proof();
        let b = proof();
        assert!(
            compose(
                caller::prepare(&a).unwrap(),
                companion::emit_stream13(&b).unwrap()
            )
            .is_err()
        );
        let original = caller::prepare(&a).unwrap();
        let mut c = companion::emit_stream13(&a).unwrap();
        c.frames[0].identity.observer += 1;
        assert!(compose(original, c).is_err());
        let original = caller::prepare(&a).unwrap();
        let mut c = companion::emit_stream13(&a).unwrap();
        let frame = c.frames.iter_mut().find(|f| !f.calls.is_empty()).unwrap();
        frame.calls[0].opcode += 1;
        assert!(compose(original, c).is_err());
        let original = caller::prepare(&a).unwrap();
        let mut c = companion::emit_stream13(&a).unwrap();
        let frame = c
            .frames
            .iter_mut()
            .find(|f| !f.stack_ingress.is_empty())
            .unwrap();
        frame.stack_ingress[0].ordinal = 12;
        assert!(compose(original, c).is_err());
    }
}

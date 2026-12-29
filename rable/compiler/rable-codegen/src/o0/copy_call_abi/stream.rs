//! Exact original conditional repeated-stream Copy stack geometry. Source
//! proof stays borrowed. Reuses the existing CopyCallFrame and call-site
//! builder rather than duplicating aggregate layout or scalar lowering.
use super::{
    stack_packet::{Ingress, Packet},
    *,
};
use crate::o0::{
    stream_callback_plan as sc,
    stream_report_abi::{Arg, Transport},
};
#[derive(Debug)]
pub(in super::super) struct StreamCallAbi<'p> {
    pub(in super::super) frames: BTreeMap<usize, CopyCallFrame<'p>>,
    pub(in super::super) sites: Vec<CallSite<'p>>,
    pub(in super::super) ingress: BTreeMap<usize, Ingress<'p>>,
    pub(in super::super) packets: Vec<Packet<'p>>,
    pub(in super::super) roots: [RootPacket<'p>; 2],
    pub(in super::super) depth: usize,
    pub(in super::super) chain_bytes: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum SourceWord {
    State { lane: usize },
    Line { lane: usize },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct RootTransfer {
    pub(in super::super) source: SourceWord,
    pub(in super::super) incoming: stack_packet::IngressLane,
    pub(in super::super) stage: StackSlot,
    pub(in super::super) outgoing: Option<StackSlot>,
}
#[derive(Debug)]
pub(in super::super) struct RootPacket<'p> {
    pub(in super::super) identity: sc::Identity,
    pub(in super::super) source: &'p Function,
    pub(in super::super) caller_layout: FrameLayout,
    pub(in super::super) wire_words: usize,
    pub(in super::super) shape: CopyShape<'p>,
    pub(in super::super) result_base: StackSlot,
    pub(in super::super) result_words: Vec<StackSlot>,
    pub(in super::super) pointer_stage: StackSlot,
    pub(in super::super) pointer_home: StackSlot,
    pub(in super::super) capture: Vec<StackSlot>,
    pub(in super::super) source_transfers: Vec<RootTransfer>,
    pub(in super::super) stack_install: Vec<usize>,
    pub(in super::super) register_install: Vec<usize>,
}
fn root_packet<'p>(
    plan: &sc::Plan<'p>,
    frame: &CopyCallFrame<'p>,
    ingress: &Ingress<'p>,
    root: sc::Identity,
) -> Result<RootPacket<'p>, String> {
    let helper = plan
        .caller
        .helpers
        .get(root.observer)
        .ok_or_else(|| err("repeated stream external root role"))?;
    if root.source != helper.source_index
        || root.symbol() != helper.symbol
        || !std::ptr::eq(frame.source(), helper.body)
        || !std::ptr::eq(ingress.source, helper.body)
        || frame.source().ret != helper.body.ret
    {
        return Err(err("repeated stream physical root identity differs"));
    }
    let ReturnKind::Hidden(shape) = frame.result_kind() else {
        return Err(err("repeated stream root hidden result absent"));
    };
    let f = &plan.caller.frame;
    let pointer_stage = f.slot(f.stages.word(0)?)?;
    let pointer_home = ingress
        .hidden_home
        .ok_or_else(|| err("repeated stream hidden home absent"))?;
    let result_base = f.slot(helper.result.word(0)?)?;
    let mut occupied = BTreeSet::from([pointer_stage.displacement()]);
    let mut result_words = vec![];
    let mut capture = vec![];
    for i in 0..shape.word_count() {
        let w = f.slot(helper.result.word(i)?)?;
        if w.displacement() != result_base.displacement() + 8 * i as i32
            || !occupied.insert(w.displacement())
        {
            return Err(err(
                "repeated stream hidden result must be independent ascending bank",
            ));
        }
        result_words.push(w);
        capture.push(frame.result_capture(i)?);
    }
    let mut transfers = vec![];
    if shape.word_count() != helper.result.words
        || helper.args.len() != 1 + ingress.lanes.len()
        || helper.args.first()
            != Some(&(
                Arg::Hidden(helper.result),
                Transport::Register(super::super::asm::Register::Rdi),
            ))
    {
        return Err(err(
            "repeated stream exact external root hidden/arity differs",
        ));
    }
    for (ordinal, (arg, transport)) in helper.args.iter().enumerate().skip(1) {
        let incoming = ingress.lane(ordinal)?;
        let stage = f.slot(f.stages.word(ordinal)?)?;
        let source = match *arg {
            Arg::State { lane, kind }
                if incoming.kind == kind
                    && incoming.projection == lane
                    && incoming.formal == frame.source().params[0] =>
            {
                SourceWord::State { lane }
            }
            Arg::Line { lane, kind }
                if incoming.kind == kind
                    && incoming.projection == 0
                    && frame.source().params.get(lane + 1) == Some(&incoming.formal) =>
            {
                SourceWord::Line { lane }
            }
            _ => {
                return Err(err(
                    "repeated stream external source argument identity differs",
                ));
            }
        };
        let outgoing = match (*transport, incoming.position) {
            (Transport::Register(r), WirePosition::Register(i))
                if super::super::asm::Register::sysv_argument(i).ok() == Some(r) =>
            {
                None
            }
            (
                Transport::Stack { caller, callee },
                WirePosition::Stack {
                    caller_rsp_offset,
                    callee_rbp_offset,
                },
            ) if caller == caller_rsp_offset && callee == callee_rbp_offset => {
                let w = f.slot(f.outgoing.word(caller / 8)?)?;
                if w.displacement() != -(f.layout.frame_bytes() as i32) + caller as i32 {
                    return Err(err(
                        "repeated stream external outgoing stack geometry differs",
                    ));
                }
                Some(w)
            }
            _ => return Err(err("repeated stream external wire position differs")),
        };
        if !occupied.insert(stage.displacement()) {
            return Err(err("repeated stream external staging alias"));
        }
        if let Some(slot) = outgoing
            && !occupied.insert(slot.displacement())
        {
            return Err(err("repeated stream external outgoing alias"));
        }
        transfers.push(RootTransfer {
            source,
            incoming,
            stage,
            outgoing,
        });
    }
    if !f.layout.frame_bytes().is_multiple_of(16)
        || transfers
            .iter()
            .map(|l| l.incoming.ordinal)
            .ne(1..helper.args.len())
    {
        return Err(err(
            "repeated stream caller alignment or canonical lane coverage",
        ));
    }
    Ok(RootPacket {
        identity: root,
        source: frame.source(),
        caller_layout: f.layout,
        wire_words: helper.args.len(),
        shape: shape.clone(),
        result_base,
        result_words,
        pointer_stage,
        pointer_home,
        capture,
        source_transfers: transfers,
        stack_install: ingress.stack_ordinals.clone(),
        register_install: ingress.register_ordinals.clone(),
    })
}
impl<'p> StreamCallAbi<'p> {
    pub(in super::super) fn build(
        plan: &sc::Plan<'p>,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        if plan.frames.is_empty()
            || plan.frames.len() > MAX_FUNCTIONS
            || plan.calls.len() > MAX_CALL_SITES
            || plan.frames.keys().ne(scratch.keys())
        {
            return Err(err("repeated stream exact closure/scratch shape"));
        }
        let program = plan.caller.abi.program();
        let mut signatures = BTreeMap::new();
        for (&id, f) in &plan.frames {
            if f.identity.source != id
                || program
                    .functions
                    .get(id)
                    .is_none_or(|src| !std::ptr::eq(src, f.source))
                || f.guards.len() != f.source.requires.len()
                || f.guards
                    .iter()
                    .zip(&f.source.requires)
                    .any(|(g, e)| !std::ptr::eq(g.source, e) || g.predicate.is_none())
            {
                return Err(err(
                    "repeated stream scoped ABI source/complete guard authority differs",
                ));
            }
            let sig = Signature::derive(f.source, true)?;
            let result_matches = match (&sig.result, &f.result) {
                (ReturnKind::Scalar(actual), sc::ResultAbi::Scalar(original)) => actual == original,
                (
                    ReturnKind::Hidden(actual),
                    sc::ResultAbi::Hidden {
                        shape,
                        wire: sc::Wire::Reg(0),
                        sentinel: 0,
                    },
                ) => actual.ty() == shape.ty() && actual.lanes() == shape.lanes(),
                _ => false,
            };
            if sig.wire_words != f.wire_words
                || sig.params.len() != f.formals.len()
                || !result_matches
            {
                return Err(err("repeated stream exact original signature differs"));
            }
            for (p, g) in sig.params.iter().zip(&f.formals) {
                if p.id != g.local
                    || p.shape.ty() != g.shape.ty()
                    || p.shape.lanes() != g.shape.lanes()
                    || p.first_wire != g.first + usize::from(sig.result.hidden())
                {
                    return Err(err(
                        "repeated stream exact nominal formal lane order differs",
                    ));
                }
            }
            signatures.insert(id, sig);
        }
        let mut max_wire = BTreeMap::<usize, usize>::new();
        let mut buffers = BTreeMap::<usize, Vec<(usize, usize, usize)>>::new();
        let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
        let mut seen = BTreeSet::new();
        for c in &plan.calls {
            let a = signatures
                .get(&c.caller.source)
                .ok_or_else(|| err("repeated stream original caller absent"))?;
            let b = signatures
                .get(&c.callee.source)
                .ok_or_else(|| err("repeated stream original callee absent"))?;
            let s = a
                .source
                .blocks
                .get(c.block)
                .and_then(|b| b.statements.get(c.statement))
                .ok_or_else(|| err("repeated stream stored call absent"))?;
            let Statement::Call {
                function,
                dest,
                args,
            } = s
            else {
                return Err(err("repeated stream stored source site not call"));
            };
            if c.caller != plan.frames[&c.caller.source].identity
                || c.callee != plan.frames[&c.callee.source].identity
                || !seen.insert((c.caller.source, c.block, c.statement))
                || !std::ptr::eq(c.source, s)
                || *function != b.source.name
                || *dest != c.destination
                || !std::ptr::eq(args.as_slice(), c.arguments)
                || !std::ptr::eq(c.requires, b.source.requires.as_slice())
                || c.live == plan.caller.abi.block_unreachable(&a.source.name, c.block)
            {
                return Err(err(
                    "repeated stream exact stored call source authority differs",
                ));
            }
            max_wire
                .entry(c.caller.source)
                .and_modify(|n| *n = (*n).max(b.wire_words))
                .or_insert(b.wire_words);
            if let ReturnKind::Hidden(shape) = &b.result {
                buffers.entry(c.caller.source).or_default().push((
                    c.block,
                    c.statement,
                    shape.word_count(),
                ));
            }
            edges
                .entry(c.caller.source)
                .or_default()
                .insert(c.callee.source);
        }
        // Verify every stored call independently again, including dead source
        // blocks. No detached or incomplete callback catalogue can hide one.
        for (&id, sig) in &signatures {
            for (block, b) in sig.source.blocks.iter().enumerate() {
                for (statement, s) in b.statements.iter().enumerate() {
                    if matches!(s, Statement::Call { .. })
                        && !seen.contains(&(id, block, statement))
                    {
                        return Err(err("repeated stream omitted original stored call site"));
                    }
                }
            }
        }
        let frames = signatures
            .iter()
            .map(|(&id, sig)| {
                Ok((
                    id,
                    CopyCallFrame::new(
                        sig,
                        scratch[&id],
                        max_wire.get(&id).copied().unwrap_or(0),
                        buffers.get(&id).map_or(&[], Vec::as_slice),
                    )?,
                ))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let ingress = frames
            .iter()
            .map(|(&id, f)| Ok((id, Ingress::from_frame(f)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        for (&id, p) in &ingress {
            let f = &plan.frames[&id];
            if p.lanes.len() != f.lanes.len() || !std::ptr::eq(p.source, f.source) {
                return Err(err("repeated stream incoming actual lane count differs"));
            }
            for (l, o) in p.lanes.iter().zip(&f.lanes) {
                let wire = match o.wire {
                    sc::Wire::Reg(i) => WirePosition::Register(i),
                    sc::Wire::Stack {
                        caller_rsp,
                        callee_rbp,
                    } => WirePosition::Stack {
                        caller_rsp_offset: caller_rsp,
                        callee_rbp_offset: callee_rbp,
                    },
                };
                if l.ordinal != o.ordinal
                    || l.projection != o.projection
                    || l.formal != o.local
                    || l.kind != o.kind
                    || l.position != wire
                {
                    return Err(err(
                        "repeated stream incoming actual canonical wire differs",
                    ));
                }
            }
        }
        let sites = plan
            .calls
            .iter()
            .map(|c| {
                build_site(
                    c.caller.source,
                    c.callee.source,
                    c.block,
                    c.statement,
                    (&signatures[&c.caller.source], &frames[&c.caller.source]),
                    (&signatures[&c.callee.source], &frames[&c.callee.source]),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let packets = sites
            .iter()
            .map(|s| Packet::from_site(&frames[&s.caller], &frames[&s.callee], s))
            .collect::<Result<Vec<_>, _>>()?;
        let roots = [
            root_packet(
                plan,
                &frames[&plan.roots[0].source],
                &ingress[&plan.roots[0].source],
                plan.roots[0],
            )?,
            root_packet(
                plan,
                &frames[&plan.roots[1].source],
                &ingress[&plan.roots[1].source],
                plan.roots[1],
            )?,
        ];
        fn depth(
            id: usize,
            edges: &BTreeMap<usize, BTreeSet<usize>>,
            frames: &BTreeMap<usize, CopyCallFrame<'_>>,
            active: &mut BTreeSet<usize>,
            done: &mut BTreeMap<usize, (usize, usize)>,
        ) -> Result<(usize, usize), String> {
            if let Some(&v) = done.get(&id) {
                return Ok(v);
            }
            if active.len() >= MAX_DEPTH || !active.insert(id) {
                return Err(err("repeated stream stored recursive/depth budget"));
            }
            let (mut d, mut b) = (1usize, 0usize);
            if let Some(targets) = edges.get(&id) {
                for &c in targets {
                    let (n, s) = depth(c, edges, frames, active, done)?;
                    d = d.max(n + 1);
                    b = b.max(s);
                }
            }
            active.remove(&id);
            b = b
                .checked_add(frames[&id].activation_bytes())
                .ok_or_else(|| err("repeated stream stack arithmetic"))?;
            if d > MAX_DEPTH || b > MAX_STACK_BYTES {
                return Err(err("repeated stream private stack bound"));
            }
            done.insert(id, (d, b));
            Ok((d, b))
        }
        let mut done = BTreeMap::new();
        let (mut deepest, mut largest) = (0, 0);
        for r in plan.roots {
            let (d, b) = depth(r.source, &edges, &frames, &mut BTreeSet::new(), &mut done)?;
            deepest = deepest.max(d);
            largest = largest.max(b);
        }
        // Include actual external effect caller activation, not just closure.
        largest = largest
            .checked_add(plan.caller.frame.layout.frame_bytes() as usize + 16)
            .ok_or_else(|| err("repeated stream total caller stack arithmetic"))?;
        if done.len() != frames.len() || largest > MAX_STACK_BYTES {
            return Err(err(
                "repeated stream disconnected closure or total stack bound",
            ));
        }
        Ok(Self {
            frames,
            sites,
            ingress,
            packets,
            roots,
            depth: deepest,
            chain_bytes: largest,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{VerifiedStreamTransition, verify_pure_stream_transition};
    use rable_mir::{RawModuleUnit, pure_stream_transition};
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
    const ONE: &str = r#"
struct State{count:u8}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    return new Step{next:new State{count},report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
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
    fn original_repeated_root_and_internal_wrapper_exact_thirteen_word_stack_packets() {
        for (source, n) in [(ONE, 1), (EIGHT, 8)] {
            let proof = proof(source);
            let plan = sc::prepare(&proof).unwrap();
            let scratch = plan.frames.keys().map(|&id| (id, 16)).collect();
            let mut abi = StreamCallAbi::build(&plan, &scratch).unwrap();
            assert!(abi.depth >= 2 && abi.chain_bytes <= 32768);
            let root = &abi.roots[1];
            assert_eq!(root.wire_words, n + 5);
            assert_eq!(root.result_words.len(), n + 5);
            assert_eq!(root.result_base, root.result_words[0]);
            assert!(std::ptr::eq(
                abi.ingress[&root.identity.source].source,
                root.source
            ));
            assert_eq!(
                abi.ingress[&root.identity.source].stack_ordinals,
                root.stack_install
            );
            assert_eq!(root.capture.len(), n + 5);
            assert_eq!(root.shape.ty(), plan.caller.result_type);
            assert!(std::ptr::eq(root.source, plan.caller.helpers[1].body));
            assert_eq!(root.identity, plan.roots[1]);
            assert_eq!(root.caller_layout, plan.caller.frame.layout);
            assert!(root.pointer_stage.displacement() < 0 && root.pointer_home.displacement() < 0);
            assert_eq!(root.register_install, (0..6).collect::<Vec<_>>());
            assert_eq!(root.stack_install, (6..n + 5).collect::<Vec<_>>());
            let mut stack_count = 0;
            for l in &root.source_transfers {
                assert_eq!(
                    l.stage,
                    plan.caller
                        .frame
                        .slot(plan.caller.frame.stages.word(l.incoming.ordinal).unwrap())
                        .unwrap()
                );
                if let Some(slot) = l.outgoing {
                    let ordinal = l.incoming.ordinal;
                    assert_eq!(
                        l.incoming.position,
                        WirePosition::Stack {
                            caller_rsp_offset: (ordinal - 6) * 8,
                            callee_rbp_offset: 16 + (ordinal - 6) * 8
                        }
                    );
                    assert_eq!(
                        slot.displacement(),
                        -(root.caller_layout.frame_bytes() as i32) + 8 * (ordinal - 6) as i32
                    );
                    stack_count += 1;
                }
            }
            assert_eq!(stack_count, (n + 5).saturating_sub(6));
            let idx = abi
                .sites
                .iter()
                .position(|s| s.caller == plan.roots[1].source)
                .unwrap();
            let packet = &abi.packets[idx];
            assert_eq!(packet.wire_words, n + 5);
            assert_eq!(packet.stack_install, root.stack_install);
            assert_eq!(packet.register_install, root.register_install);
            assert!(packet.hidden.is_some() && packet.scalar.is_none());
            assert!(std::ptr::eq(packet.caller, root.source));
            assert!(std::ptr::eq(
                packet.callee,
                plan.caller.abi.entries().original_step
            ));
            assert!(matches!(packet.source, Statement::Call { .. }));
            assert_eq!(packet.transfers.len(), n + 4);
            let s = &mut abi.sites[idx];
            s.wire_words -= 1;
            assert!(Packet::from_site(&abi.frames[&s.caller], &abi.frames[&s.callee], s).is_err());
            s.wire_words += 1;
            s.arguments[0].lanes[0].ordinal += 1;
            assert!(Packet::from_site(&abi.frames[&s.caller], &abi.frames[&s.callee], s).is_err());
        }
    }
    #[test]
    fn same_packet_geometry_reuses_original_file_fold_without_duplicate_layout() {
        use crate::o0::{copy_lower::selected::fold as lowering, file_fold_callback_plan as fc};
        use rable_logic::file_fold::verify_fixed_file_fold;
        use rable_mir::pure_file_fold::lower_standalone;
        let source = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../examples/bounded-file-fold/main.rb"
        ));
        let pure = lower_standalone(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&pure, 4096).unwrap();
        let plan = lowering::prepare(fc::Source::Fold(&proof)).unwrap();
        for f in plan.fold.abi.frames.values() {
            let ingress = Ingress::from_frame(f).unwrap();
            assert!(std::ptr::eq(ingress.source, f.source()));
            assert_eq!(ingress.layout, f.layout());
        }
        assert!(!plan.fold.abi.sites.is_empty());
        for s in &plan.fold.abi.sites {
            let packet = Packet::from_site(
                &plan.fold.abi.frames[&s.caller],
                &plan.fold.abi.frames[&s.callee],
                s,
            )
            .unwrap();
            assert_eq!(packet.wire_words, s.wire_words);
            assert_eq!(
                packet.transfers.len() + usize::from(packet.hidden.is_some()),
                s.wire_words
            );
        }
    }
}

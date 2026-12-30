//! Cross-profile fixed Copy stack transport catalogue. Only an original
//! proof-derived CopyCallFrame/CallSite can yield a packet. No new frame
//! allocation, runtime pointer, machine instruction, or source admission.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct IngressLane {
    pub(in super::super) formal: usize,
    pub(in super::super) projection: usize,
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: WordKind,
    pub(in super::super) position: WirePosition,
    pub(in super::super) home: StackSlot,
}
#[derive(Debug)]
pub(in super::super) struct Ingress<'p> {
    pub(in super::super) source: &'p Function,
    pub(in super::super) layout: FrameLayout,
    pub(in super::super) hidden_home: Option<StackSlot>,
    pub(in super::super) lanes: Vec<IngressLane>,
    /// All actual incoming registers must be saved before any scratch use.
    /// Then load positive RBP stack lanes in ascending ordinal order.
    pub(in super::super) register_ordinals: Vec<usize>,
    pub(in super::super) stack_ordinals: Vec<usize>,
}
impl<'p> Ingress<'p> {
    pub(in super::super) fn from_frame(frame: &CopyCallFrame<'p>) -> Result<Self, String> {
        let source = frame.source();
        let sig = Signature::derive_mode(source, true, frame.mode)?;
        let hidden_home = if sig.result.hidden() {
            Some(frame.returned_pointer()?)
        } else {
            None
        };
        let mut occupied = BTreeSet::new();
        if let Some(slot) = hidden_home {
            occupied.insert(slot.displacement());
        }
        let mut lanes = vec![];
        if frame.parameters().len() != sig.params.len() {
            return Err(err("stack ingress exact formal count"));
        }
        for (p, s) in frame.parameters().iter().zip(&sig.params) {
            if p.formal != s.id
                || p.first_wire != s.first_wire
                || p.shape.ty() != s.shape.ty()
                || p.shape.lanes() != s.shape.lanes()
                || p.lanes.len() != s.shape.word_count()
            {
                return Err(err("stack ingress exact nominal formal identity"));
            }
            for (projection, l) in p.lanes.iter().enumerate() {
                let ordinal = s.first_wire + projection;
                let home = frame.local_word(s.id, projection)?;
                if l.ordinal != ordinal
                    || l.kind != s.shape.lanes()[projection]
                    || l.position != WirePosition::new(ordinal)?
                    || l.received_in != home
                    || !occupied.insert(home.displacement())
                    || home.displacement() >= 0
                {
                    return Err(err("stack ingress source/home/ordinal differs"));
                }
                lanes.push(IngressLane {
                    formal: s.id,
                    projection,
                    ordinal,
                    kind: l.kind,
                    position: l.position,
                    home,
                });
            }
        }
        let first = usize::from(hidden_home.is_some());
        if lanes.iter().map(|l| l.ordinal).ne(first..sig.wire_words) {
            return Err(err("stack ingress missing/reordered canonical source lane"));
        }
        let register_ordinals = (0..sig.wire_words.min(REG_ARGS)).collect::<Vec<_>>();
        let stack_ordinals = (REG_ARGS..sig.wire_words).collect::<Vec<_>>();
        if !frame.layout().frame_bytes().is_multiple_of(16) {
            return Err(err("stack ingress frame alignment"));
        }
        Ok(Self {
            source,
            layout: frame.layout(),
            hidden_home,
            lanes,
            register_ordinals,
            stack_ordinals,
        })
    }
    pub(in super::super) fn lane(&self, ordinal: usize) -> Result<IngressLane, String> {
        self.lanes
            .iter()
            .find(|l| l.ordinal == ordinal)
            .copied()
            .ok_or_else(|| err("incoming requested ordinal is not original source lane"))
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct Transfer {
    pub(in super::super) incoming: IngressLane,
    pub(in super::super) stage: StackSlot,
    pub(in super::super) outgoing: Option<StackSlot>,
}
#[derive(Debug)]
pub(in super::super) struct Packet<'p> {
    pub(in super::super) caller: &'p Function,
    pub(in super::super) callee: &'p Function,
    pub(in super::super) source: &'p Statement,
    pub(in super::super) wire_words: usize,
    pub(in super::super) transfers: Vec<Transfer>,
    pub(in super::super) hidden: Option<HiddenResult<'p>>,
    pub(in super::super) scalar: Option<(WordKind, StackSlot)>,
    /// Required install phases: all source words staged first; stack first
    /// (scratch RAX allowed), then six ABI registers, then exact CALL.
    pub(in super::super) stack_install: Vec<usize>,
    pub(in super::super) register_install: Vec<usize>,
}
impl<'p> Packet<'p> {
    pub(in super::super) fn from_site(
        caller: &CopyCallFrame<'p>,
        callee: &CopyCallFrame<'p>,
        site: &CallSite<'p>,
    ) -> Result<Self, String> {
        let c = caller.source();
        let h = callee.source();
        let source = c
            .blocks
            .get(site.block)
            .and_then(|b| b.statements.get(site.statement))
            .ok_or_else(|| err("stack packet original call absent"))?;
        let Statement::Call {
            function,
            dest,
            args,
        } = source
        else {
            return Err(err("stack packet original site not call"));
        };
        if caller.mode != callee.mode {
            return Err(err("stack packet mode differs"));
        }
        let sig = Signature::derive_mode(h, true, callee.mode)?;
        let ingress = Ingress::from_frame(callee)?;
        if *function != h.name
            || *dest != site.destination
            || args.len() != sig.params.len()
            || site.arguments.len() != args.len()
            || site.wire_words != sig.wire_words
            || caller.local_shape(*dest)?.ty() != &h.ret
        {
            return Err(err("stack packet original call source/target/type differs"));
        }
        let mut transfers = vec![];
        let mut occupied = BTreeSet::new();
        for ((a, p), actual) in site.arguments.iter().zip(&sig.params).zip(args) {
            if !std::ptr::eq(a.actual, actual)
                || a.formal != p.id
                || a.first_wire != p.first_wire
                || a.shape.ty() != p.shape.ty()
                || a.shape.lanes() != p.shape.lanes()
                || a.lanes.len() != p.shape.word_count()
            {
                return Err(err("stack packet detached or changed actual/formal"));
            }
            for (i, l) in a.lanes.iter().enumerate() {
                let ordinal = p.first_wire + i;
                let incoming = ingress.lane(ordinal)?;
                let stage = caller.staging(ordinal)?;
                let outgoing = match incoming.position {
                    WirePosition::Register(_) => None,
                    WirePosition::Stack {
                        caller_rsp_offset,
                        callee_rbp_offset,
                    } => {
                        if callee_rbp_offset != caller_rsp_offset + 16 {
                            return Err(err("stack packet cross-frame displacement"));
                        }
                        Some(caller.outgoing_word(ordinal)?)
                    }
                };
                if l.ordinal != ordinal
                    || l.kind != incoming.kind
                    || l.received_in != incoming.home
                    || l.position != incoming.position
                    || l.staged_in != stage
                    || l.outgoing != outgoing
                    || !occupied.insert(stage.displacement())
                {
                    return Err(err("stack packet lane carrier mismatch"));
                }
                if let Some(slot) = outgoing
                    && !occupied.insert(slot.displacement())
                {
                    return Err(err("stack packet outgoing aliases stage"));
                }
                transfers.push(Transfer {
                    incoming,
                    stage,
                    outgoing,
                });
            }
        }
        let (hidden, scalar) = match (&site.result, &sig.result) {
            (SiteResult::Hidden(r), ReturnKind::Hidden(shape)) => {
                let bank = caller.hidden_buffer(site.block, site.statement)?;
                if r.shape.ty() != shape.ty()
                    || r.shape.lanes() != shape.lanes()
                    || r.pointer_stage != caller.staging(0)?
                    || Some(r.pointer_spill) != ingress.hidden_home
                    || r.base != bank.ascending(caller.layout(), 0)?
                    || r.buffer.len() != shape.word_count()
                    || r.capture.len() != shape.word_count()
                    || r.destination.len() != shape.word_count()
                    || !occupied.insert(r.pointer_stage.displacement())
                {
                    return Err(err("stack packet exact hidden pointer provenance differs"));
                }
                // Empty aggregate pointer still names its reserved distinct anchor.
                if shape.word_count() == 0 && !occupied.insert(r.base.displacement()) {
                    return Err(err("stack packet empty result anchor aliases another bank"));
                }
                let mut callee_capture = BTreeSet::new();
                if let Some(home) = ingress.hidden_home {
                    callee_capture.insert(home.displacement());
                }
                for lane in &ingress.lanes {
                    callee_capture.insert(lane.home.displacement());
                }
                for i in 0..shape.word_count() {
                    if r.buffer[i] != bank.ascending(caller.layout(), i)?
                        || r.buffer[i].displacement() != r.base.displacement() + 8 * i as i32
                        || r.capture[i] != callee.result_capture(i)?
                        || r.destination[i] != caller.local_word(*dest, i)?
                        || !occupied.insert(r.buffer[i].displacement())
                        || !occupied.insert(r.destination[i].displacement())
                        || !callee_capture.insert(r.capture[i].displacement())
                    {
                        return Err(err("stack packet hidden result lane/alias differs"));
                    }
                }
                (Some(r.clone()), None)
            }
            (SiteResult::Scalar { kind, destination }, ReturnKind::Scalar(expected))
                if kind == expected
                    && *destination == caller.local_word(*dest, 0)?
                    && occupied.insert(destination.displacement()) =>
            {
                (None, Some((*kind, *destination)))
            }
            _ => return Err(err("stack packet result nominal ABI differs")),
        };
        let first = usize::from(hidden.is_some());
        if transfers
            .iter()
            .map(|l| l.incoming.ordinal)
            .ne(first..site.wire_words)
        {
            return Err(err("stack packet missing original actual/formal word"));
        }
        if !caller.layout().frame_bytes().is_multiple_of(16) {
            return Err(err("stack packet pre-CALL alignment"));
        }
        Ok(Self {
            caller: c,
            callee: h,
            source,
            wire_words: site.wire_words,
            transfers,
            hidden,
            scalar,
            stack_install: ingress.stack_ordinals,
            register_install: ingress.register_ordinals,
        })
    }
}

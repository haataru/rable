//! Exact scoped multi-root fold/formatter stack geometry. No unrestricted
//! ordinary proof token is manufactured; original conditional view remains
//! the only source of reachability and proof authority.
use super::*;
use crate::o0::file_fold_callback_plan as fc;
#[derive(Debug)]
pub(in super::super) struct FoldCallAbi<'p> {
    pub(in super::super) namespace: fc::Namespace,
    pub(in super::super) frames: BTreeMap<usize, CopyCallFrame<'p>>,
    pub(in super::super) sites: Vec<CallSite<'p>>,
    pub(in super::super) depth: usize,
    pub(in super::super) chain_bytes: usize,
    pub(in super::super) stack_arguments: BTreeSet<usize>,
}
impl<'p> FoldCallAbi<'p> {
    pub(in super::super) fn build(
        plan: &fc::Plan<'p>,
        namespace: fc::Namespace,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        let graph = match namespace {
            fc::Namespace::Fold => &plan.fold,
            fc::Namespace::Formatter => plan
                .formatter
                .as_ref()
                .ok_or_else(|| err("formatter scoped plan absent"))?,
        };
        if graph.frames.is_empty()
            || graph.frames.len() > MAX_FUNCTIONS
            || graph.calls.len() > MAX_CALL_SITES
            || graph.frames.keys().ne(scratch.keys())
        {
            return Err(err("scoped fold stack/closure extent"));
        }
        let program = match namespace {
            fc::Namespace::Fold => plan.fold_abi().program(),
            fc::Namespace::Formatter => plan
                .report_abi()
                .ok_or_else(|| err("formatter scoped proof absent"))?
                .formatter_program(),
        };
        if !std::ptr::eq(graph.program, program) {
            return Err(err("scoped fold exact Program view differs"));
        }
        let dead = |f: &Function, b: usize| match namespace {
            fc::Namespace::Fold => plan.fold_abi().block_unreachable(&f.name, b),
            fc::Namespace::Formatter => plan
                .report_abi()
                .unwrap()
                .formatter_block_unreachable(&f.name, b),
        };
        let mut signatures = BTreeMap::new();
        let mut stack_arguments = BTreeSet::new();
        for (&id, f) in &graph.frames {
            if f.identity.source != id
                || f.identity.namespace != namespace
                || program
                    .functions
                    .get(id)
                    .is_none_or(|src| !std::ptr::eq(src, f.source))
                || f.contracts.len() != f.source.requires.len()
                || f.contracts
                    .iter()
                    .zip(&f.source.requires)
                    .any(|(c, e)| !std::ptr::eq(c.source, e) || c.predicate.is_none())
            {
                return Err(err(
                    "original scoped fold source/contract authority differs",
                ));
            }
            let sig = Signature::derive(f.source, true)?;
            if sig.wire_words != f.wire_words
                || sig.params.len() != f.formals.len()
                || sig.result.hidden() != matches!(f.result, fc::Return::Hidden { .. })
            {
                return Err(err("scoped fold original signature differs"));
            }
            if sig.wire_words > REG_ARGS {
                stack_arguments.insert(id);
            }
            for (p, g) in sig.params.iter().zip(&f.formals) {
                if p.id != g.local
                    || p.first_wire != g.lanes.first().map_or(p.first_wire, |l| l.ordinal)
                    || p.shape.ty() != g.shape.ty()
                    || p.shape.lanes() != g.shape.lanes()
                {
                    return Err(err("scoped fold exact formal lanes"));
                }
            }
            signatures.insert(id, sig);
        }
        let mut max_wire = BTreeMap::new();
        let mut buffers = BTreeMap::<usize, Vec<(usize, usize, usize)>>::new();
        let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
        let mut seen = BTreeSet::new();
        for c in &graph.calls {
            let a = signatures
                .get(&c.caller.source)
                .ok_or_else(|| err("scoped fold caller absent"))?;
            let b = signatures
                .get(&c.callee.source)
                .ok_or_else(|| err("scoped fold callee absent"))?;
            let Statement::Call {
                function,
                dest,
                args,
            } = a
                .source
                .blocks
                .get(c.block)
                .and_then(|b| b.statements.get(c.statement))
                .ok_or_else(|| err("scoped fold call source site absent"))?
            else {
                return Err(err("scoped fold original site not call"));
            };
            if c.caller.namespace != namespace
                || c.callee.namespace != namespace
                || !seen.insert((c.caller.source, c.block, c.statement))
                || *function != b.source.name
                || *dest != c.destination
                || !std::ptr::eq(args.as_slice(), c.arguments)
                || !std::ptr::eq(c.requires, b.source.requires.as_slice())
                || c.live == dead(a.source, c.block)
                || c.wire_words != b.wire_words
                || c.hidden_result != b.result.hidden()
            {
                return Err(err("exact scoped fold stored call differs"));
            }
            max_wire
                .entry(c.caller.source)
                .and_modify(|n: &mut usize| *n = (*n).max(b.wire_words))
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
        let frames = signatures
            .iter()
            .map(|(&id, s)| {
                Ok((
                    id,
                    CopyCallFrame::new(
                        s,
                        scratch[&id],
                        max_wire.get(&id).copied().unwrap_or(0),
                        buffers.get(&id).map_or(&[], Vec::as_slice),
                    )?,
                ))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        for (&id, f) in &frames {
            let original = &graph.frames[&id];
            if !std::ptr::eq(f.source(), original.source) {
                return Err(err("scoped fold frame source differs"));
            }
            match (f.result_kind(), &original.result) {
                (ReturnKind::Scalar(a), fc::Return::Scalar(b)) if a == b => {}
                (
                    ReturnKind::Hidden(a),
                    fc::Return::Hidden {
                        shape,
                        ordinal: 0,
                        position: fc::WirePosition::Register(0),
                        sentinel: 0,
                    },
                ) if a.ty() == shape.ty() && a.lanes() == shape.lanes() => {}
                _ => return Err(err("scoped fold result identity differs")),
            }
            for (p, original) in f.parameters().iter().zip(&original.formals) {
                if p.formal != original.local || p.lanes.len() != original.lanes.len() {
                    return Err(err("scoped fold formal ingress differs"));
                }
                for (lane, o) in p.lanes.iter().zip(&original.lanes) {
                    let pos = match o.position {
                        fc::WirePosition::Register(r) => WirePosition::Register(r),
                        fc::WirePosition::Stack {
                            outgoing_bytes,
                            incoming_rbp_bytes,
                        } => WirePosition::Stack {
                            caller_rsp_offset: outgoing_bytes,
                            callee_rbp_offset: incoming_rbp_bytes,
                        },
                    };
                    if lane.ordinal != o.ordinal || lane.kind != o.kind || lane.position != pos {
                        return Err(err("scoped fold actual ingress wire differs"));
                    }
                }
            }
        }
        let sites = graph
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
                return Err(err("scoped fold recursive/depth budget"));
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
                .ok_or_else(|| err("scoped fold stack arithmetic"))?;
            if d > MAX_DEPTH || b > MAX_STACK_BYTES {
                return Err(err("scoped fold stack exceeds private bound"));
            }
            done.insert(id, (d, b));
            Ok((d, b))
        }
        let mut done = BTreeMap::new();
        let (mut deepest, mut largest) = (0, 0);
        for (_, root) in &graph.roots {
            let (d, b) = depth(
                root.source,
                &edges,
                &frames,
                &mut BTreeSet::new(),
                &mut done,
            )?;
            deepest = deepest.max(d);
            largest = largest.max(b);
        }
        if done.len() != frames.len() {
            return Err(err("scoped fold disconnected stack closure"));
        }
        Ok(Self {
            namespace,
            frames,
            sites,
            depth: deepest,
            chain_bytes: largest,
            stack_arguments,
        })
    }
}

//! Source-bound wide scalar call catalog for the future multi-function O0
//! route. Metadata only: no emitter, public admission, or executable token.
//! Caller scratch sizes are shape inputs, not evidence that a body can be
//! lowered. The later exact body planner must derive those sizes internally.
use super::width_abi::{ScalarTransport, WideCall, WideFrame};
use rable_logic::VerifiedProgram;
use rable_mir::{Place, Statement, Terminator};
use std::collections::{BTreeMap, BTreeSet};

const MAX_FUNCTIONS: usize = 16;
const MAX_CALL_SITES: usize = 4096;
const MAX_DEPTH: usize = 8;
const MAX_CHAIN_BYTES: usize = 32 * 1024;

fn err(why: &str) -> String {
    format!("private wide O0 call catalog: {why}")
}

#[derive(Debug)]
pub(super) struct WideSite<'p> {
    pub(super) caller: usize,
    pub(super) callee: usize,
    pub(super) call: WideCall<'p>,
}

#[derive(Debug)]
pub(super) struct WideCallCatalog<'p> {
    proof: &'p VerifiedProgram,
    entry: usize,
    frames: BTreeMap<usize, WideFrame<'p>>,
    sites: Vec<WideSite<'p>>,
    max_depth: usize,
    max_chain_bytes: usize,
}

fn visit(
    id: usize,
    adjacency: &[BTreeSet<usize>],
    frames: &BTreeMap<usize, WideFrame<'_>>,
    active: &mut BTreeSet<usize>,
    visited: &mut BTreeMap<usize, (usize, usize)>,
) -> Result<(usize, usize), String> {
    if let Some(&known) = visited.get(&id) {
        return Ok(known);
    }
    if active.len() >= MAX_DEPTH || !active.insert(id) {
        return Err(err("recursive or excessively deep stored call graph"));
    }
    let mut child_depth = 0;
    let mut child_bytes = 0;
    for &next in &adjacency[id] {
        let (depth, bytes) = visit(next, adjacency, frames, active, visited)?;
        child_depth = child_depth.max(depth);
        child_bytes = child_bytes.max(bytes);
    }
    active.remove(&id);
    let depth = child_depth + 1;
    let bytes = frames
        .get(&id)
        .ok_or_else(|| err("missing closure frame"))?
        .activation_bytes()
        .checked_add(child_bytes)
        .ok_or_else(|| err("activation chain extent overflow"))?;
    if depth > MAX_DEPTH || bytes > MAX_CHAIN_BYTES {
        return Err(err("stored call chain exceeds private budget"));
    }
    visited.insert(id, (depth, bytes));
    Ok((depth, bytes))
}

/// Exact original IDs from stored calls, including proof-dead sites.
/// This only selects the closure; build still independently validates
/// frame shape, source calls, guards, acyclicity and chain limits.
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn selected_ids(
    proof: &VerifiedProgram,
    entry: usize,
) -> Result<BTreeSet<usize>, String> {
    let source = &proof.program().functions;
    if source.is_empty() || source.len() > MAX_FUNCTIONS || entry >= source.len() {
        return Err(err("selected original function extent"));
    }
    let mut names = BTreeMap::new();
    for (id, function) in source.iter().enumerate() {
        if names.insert(function.name.as_str(), id).is_some() {
            return Err(err("duplicate original function identity"));
        }
    }
    let mut result = BTreeSet::new();
    let mut queue = vec![entry];
    while let Some(id) = queue.pop() {
        if !result.insert(id) {
            continue;
        }
        let function = &source[id];
        if function.name == "main" || function.blocks.len() > super::MAX_BLOCKS {
            return Err(err(
                "selected closure includes main or out-of-bound block shape",
            ));
        }
        let mut count = 0usize;
        for block in &function.blocks {
            count = count
                .checked_add(block.statements.len())
                .filter(|&n| n <= super::MAX_STATEMENTS)
                .ok_or_else(|| err("selected statement extent"))?;
            for statement in &block.statements {
                if let Statement::Call { function: name, .. } = statement {
                    let callee = *names
                        .get(name.as_str())
                        .ok_or_else(|| err("selected source callee absent"))?;
                    queue.push(callee);
                }
            }
        }
    }
    Ok(result)
}

impl<'p> WideCallCatalog<'p> {
    pub(super) fn from_proof(
        proof: &'p VerifiedProgram,
        scratch_words: &[usize],
    ) -> Result<Self, String> {
        Self::from_proof_transport(proof, scratch_words, ScalarTransport::Register6)
    }

    /// Whole original ordinary program, not the selected object closure.
    pub(super) fn from_proof_transport(
        proof: &'p VerifiedProgram,
        scratch_words: &[usize],
        transport: ScalarTransport,
    ) -> Result<Self, String> {
        let program = proof.program();
        let functions = &program.functions;
        if !(2..=MAX_FUNCTIONS).contains(&functions.len()) || scratch_words.len() != functions.len()
        {
            return Err(err("expected exact bounded multi-function scratch table"));
        }
        let mut names = BTreeMap::new();
        for (i, f) in functions.iter().enumerate() {
            if names.insert(f.name.as_str(), i).is_some() {
                return Err(err("duplicate original function identity"));
            }
        }
        let entry = *names
            .get("main")
            .ok_or_else(|| err("original main absent"))?;
        if !functions[entry].params.is_empty() {
            return Err(err("original main must be parameterless"));
        }
        let scratch = scratch_words.iter().copied().enumerate().collect();
        Self::build(proof, entry, &scratch, transport, None)
    }

    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn from_selected_proof(
        proof: &'p VerifiedProgram,
        entry: usize,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        if !scratch.keys().copied().eq(selected_ids(proof, entry)?) {
            return Err(err("selected scratch table does not match stored closure"));
        }
        Self::build(proof, entry, scratch, ScalarTransport::Register6, None)
    }

    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn from_selected_stack8_proof(
        proof: &'p VerifiedProgram,
        entry: usize,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        if !scratch.keys().copied().eq(selected_ids(proof, entry)?) {
            return Err(err("selected stack8 scratch table differs"));
        }
        Self::build(proof, entry, scratch, ScalarTransport::Stack8, None)
    }
    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn from_selected_stack32_proof(
        proof: &'p VerifiedProgram,
        entry: usize,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        if !scratch.keys().copied().eq(selected_ids(proof, entry)?) {
            return Err(err("selected stack32 scratch table differs"));
        }
        Self::build(proof, entry, scratch, ScalarTransport::Stack32, None)
    }
    #[cfg(any(test, feature = "own-o0-line-model"))]
    pub(super) fn from_line(
        line: &super::line_callback_plan::ScalarLine<'p>,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        let plan = line.plan();
        if !scratch.keys().eq(plan.frames.keys()) {
            return Err(err("line source closure scratch differs"));
        }
        Self::build(
            plan.ordinary,
            plan.selected,
            scratch,
            ScalarTransport::Register6,
            Some(line),
        )
    }
    fn build(
        proof: &'p VerifiedProgram,
        entry: usize,
        scratch: &BTreeMap<usize, usize>,
        transport: ScalarTransport,
        #[cfg(any(test, feature = "own-o0-line-model"))] line: Option<
            &super::line_callback_plan::ScalarLine<'p>,
        >,
        #[cfg(not(any(test, feature = "own-o0-line-model")))] line: Option<&()>,
    ) -> Result<Self, String> {
        #[cfg(not(any(test, feature = "own-o0-line-model")))]
        if line.is_some() {
            return Err(err("line mode requires explicit model feature"));
        }
        if line.is_some() && transport != ScalarTransport::Register6 {
            return Err(err("line source retains original six-word transport"));
        }
        let limit = transport.limit();
        let functions = &proof.program().functions;
        let mut names = BTreeMap::new();
        for (i, f) in functions.iter().enumerate() {
            if names.insert(f.name.as_str(), i).is_some() {
                return Err(err("duplicate original function identity"));
            }
        }
        let mut adjacency = vec![BTreeSet::new(); functions.len()];
        let mut staged = vec![0usize; functions.len()];
        let mut stored = Vec::new();
        for &caller in scratch.keys() {
            let function = functions
                .get(caller)
                .ok_or_else(|| err("closure source absent"))?;
            if function.blocks.len() > super::MAX_BLOCKS || function.entry >= function.blocks.len()
            {
                return Err(err("original function block extent"));
            }
            let mut statement_count = 0usize;
            for (block, body) in function.blocks.iter().enumerate() {
                statement_count = statement_count
                    .checked_add(body.statements.len())
                    .filter(|&n| n <= super::MAX_STATEMENTS)
                    .ok_or_else(|| err("original function statement extent"))?;
                for (statement, operation) in body.statements.iter().enumerate() {
                    match operation {
                        Statement::Call {
                            function: name,
                            args,
                            ..
                        } => {
                            let callee = *names
                                .get(name.as_str())
                                .ok_or_else(|| err("stored call target absent"))?;
                            if callee == entry
                                || !scratch.contains_key(&callee)
                                || args.len() > limit
                                || stored.len() == MAX_CALL_SITES
                            {
                                return Err(err("stored call root, arity or site bound"));
                            }
                            // Include proof-dead calls, not just emitted ones.
                            adjacency[caller].insert(callee);
                            staged[caller] = staged[caller].max(args.len());
                            stored.push((caller, block, statement, callee));
                        }
                        Statement::Assign {
                            place: Place::Local(local),
                            value,
                        } if function
                            .locals
                            .get(*local)
                            .is_some_and(|l| l.ty == value.ty) => {}
                        Statement::Assign { .. } => return Err(err("unsupported stored place")),
                        Statement::Check { id, .. }
                            if proof.check_proved(&function.name, *id)
                                || proof.block_unreachable(&function.name, block) => {}
                        Statement::Check { .. } => return Err(err("live original check unproved")),
                    }
                }
                match &body.terminator {
                    Terminator::Goto(to) if *to < function.blocks.len() => {}
                    Terminator::Branch {
                        condition,
                        then_block,
                        else_block,
                    } if condition.ty == rable_mir::Ty::Bool
                        && *then_block < function.blocks.len()
                        && *else_block < function.blocks.len() => {}
                    Terminator::Return(value) if value.ty == function.ret => {}
                    Terminator::Unreachable if proof.block_unreachable(&function.name, block) => {}
                    _ => return Err(err("invalid stored source terminator")),
                }
            }
        }
        let frames = scratch
            .iter()
            .map(|(&id, &words)| {
                let frame = if limit > 6 {
                    WideFrame::new_for_transport(&functions[id], words, staged[id], transport)?
                } else {
                    #[cfg(any(test, feature = "own-o0-line-model"))]
                    {
                        if let Some(line) = line {
                            WideFrame::from_line(line, id, words, staged[id])?
                        } else {
                            WideFrame::from_proof(proof, id, words, staged[id])?
                        }
                    }
                    #[cfg(not(any(test, feature = "own-o0-line-model")))]
                    {
                        WideFrame::from_proof(proof, id, words, staged[id])?
                    }
                };
                Ok((id, frame))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let mut visited = BTreeMap::new();
        let (max_depth, max_chain_bytes) = visit(
            entry,
            &adjacency,
            &frames,
            &mut BTreeSet::new(),
            &mut visited,
        )?;
        if visited.len() != scratch.len() {
            return Err(err(
                "stored graph does not close over all original functions",
            ));
        }
        #[cfg(any(test, feature = "own-o0-line-model"))]
        if let Some(line) = line {
            let source = &line.plan().calls;
            if source.len() != stored.len()
                || stored.iter().any(|&(caller, block, statement, callee)| {
                    !source.iter().any(|c| {
                        c.caller == caller
                            && c.block == block
                            && c.statement == statement
                            && c.callee == callee
                            && !c.aggregate
                    })
                })
            {
                return Err(err(
                    "actual line ABI stored calls differ from source catalog",
                ));
            }
        }
        let sites = stored
            .into_iter()
            .map(|(caller, block, statement, callee)| {
                let call = WideCall::new(&frames[&caller], &frames[&callee], block, statement)?;
                if !std::ptr::eq(call.caller, &functions[caller])
                    || !std::ptr::eq(call.callee, &functions[callee])
                {
                    return Err(err("stored call identities differ from original proof"));
                }
                Ok(WideSite {
                    caller,
                    callee,
                    call,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(Self {
            proof,
            entry,
            frames,
            sites,
            max_depth,
            max_chain_bytes,
        })
    }

    pub(super) fn proof(&self) -> &'p VerifiedProgram {
        self.proof
    }
    pub(super) fn entry(&self) -> usize {
        self.entry
    }
    pub(super) fn frame(&self, id: usize) -> Option<&WideFrame<'p>> {
        self.frames.get(&id)
    }
    pub(super) fn sites(&self) -> &[WideSite<'p>] {
        &self.sites
    }
    pub(super) fn max_depth(&self) -> usize {
        self.max_depth
    }
    pub(super) fn max_chain_bytes(&self) -> usize {
        self.max_chain_bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }

    #[test]
    fn original_wide_call_catalog_binds_typed_roles_without_emission() {
        let p = proof(
            "#[verified] #[total] fn identity(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return identity(x,true,u);}",
        );
        let catalog = WideCallCatalog::from_proof(&p, &[2, 2]).unwrap();
        assert!(std::ptr::eq(catalog.proof(), &p));
        assert_eq!(catalog.max_depth(), 2);
        let root = catalog.frame(catalog.entry()).unwrap();
        assert_eq!(root.source().name, "main");
        assert_eq!(root.staging_words(), 3);
        assert_eq!(catalog.sites().len(), 1);
        let site = &catalog.sites()[0];
        assert_eq!(site.caller, catalog.entry());
        let child = catalog.frame(site.callee).unwrap();
        assert_eq!(child.source().name, "identity");
        assert_eq!(
            catalog.max_chain_bytes(),
            root.activation_bytes() + child.activation_bytes()
        );
        for (i, arg) in site.call.arguments.iter().enumerate() {
            assert_eq!(arg.staged_in, root.staging(i).unwrap());
            assert_eq!(arg.received_in, child.parameters()[i].received_in);
        }
        let a = &site.call.arguments[0];
        assert!(a.observe(u64::MAX, u64::MAX, u64::MAX).is_ok());
        assert!(a.observe(u64::MAX, 255, u64::MAX).is_err());
        assert!(
            site.call
                .observe_result(u64::MAX, u64::MAX, u64::MAX)
                .is_ok()
        );
        assert!(site.call.observe_result(u64::MAX, 255, 255).is_err());
        assert!(WideCallCatalog::from_proof(&p, &[256, 256]).is_err());
        assert!(WideCallCatalog::from_proof(&p, &[2]).is_err());
    }

    #[test]
    fn missing_closed_original_graph_rejects_even_if_all_functions_verified() {
        let p = proof(
            "#[verified] #[total] fn unused()->u8 ensures{result==7}{return 7;} #[verified] #[total] fn main()->u8 ensures{result==42}{return 42;}",
        );
        assert!(WideCallCatalog::from_proof(&p, &[0, 0]).is_err());
    }
}

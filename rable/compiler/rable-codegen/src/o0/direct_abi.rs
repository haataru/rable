//! Source-only design of the next closed O0 direct scalar-call ABI.
//! This is deliberately not wired into the first scalar emitter. The
//! catalog below creates metadata from a sealed VerifiedProgram, but
//! supplies neither an emitter nor executable admission.
use super::abi::{ScalarWord, SignatureMetadata};
use super::asm::{FrameLayout, StackSlot};
use rable_logic::VerifiedProgram;
use rable_mir::{Expr, ExprKind, Function, Program, Statement, Ty};
use std::collections::{BTreeMap, BTreeSet};

const MAX_FUNCTIONS: usize = 64;
const MAX_CALL_SITES: usize = 4096;
const MAX_WORDS: usize = 256;
const MAX_DEPTH: usize = 8;
const MAX_CHAIN_BYTES: usize = 32 * 1024;

fn err(message: &str) -> String {
    format!("private direct O0 ABI design: {message}")
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct FunctionId(usize);
impl FunctionId {
    pub(super) fn index(self) -> usize {
        self.0
    }
}

fn first_word(ty: &Ty) -> Result<ScalarWord, String> {
    let kind = ScalarWord::from_ty(ty)?;
    if !matches!(kind, ScalarWord::U64 | ScalarWord::Bool) {
        return Err(err("direct call design only covers exact u64 and bool"));
    }
    Ok(kind)
}

/// The three nonoverlapping fixed word banks of one activation. Locals
/// and temporaries survive nested direct calls in the caller's own frame.
/// The staging bank is only overwritten while preparing a later call in
/// this same activation; evaluation of arguments must use scratch, never
/// borrow staging positions from an already prepared argument.
#[derive(Clone, Debug)]
pub(super) struct FunctionFrame {
    layout: FrameLayout,
    locals: usize,
    scratch: usize,
    staging: usize,
}
impl FunctionFrame {
    pub(super) fn new(locals: usize, scratch: usize, staging: usize) -> Result<Self, String> {
        if staging > 6 {
            return Err(err("stack-argument transport is not designed"));
        }
        let count = locals
            .checked_add(scratch)
            .and_then(|n| n.checked_add(staging))
            .filter(|&n| n <= MAX_WORDS)
            .ok_or_else(|| err("combined word banks exceed frame budget"))?;
        let layout =
            FrameLayout::new(count).map_err(|why| format!("O0 assembler frame: {why:?}"))?;
        let bytes = count.div_ceil(2) * 16;
        if layout.slot_count() != count || layout.frame_bytes() as usize != bytes {
            return Err(err("assembler reservation differs from ABI banks"));
        }
        for i in 0..count {
            let slot = layout
                .slot(i)
                .map_err(|why| format!("O0 assembler slot: {why:?}"))?;
            if slot.displacement() != -((i as i32 + 1) * 8) {
                return Err(err("assembler role displacement differs"));
            }
        }
        Ok(Self {
            layout,
            locals,
            scratch,
            staging,
        })
    }

    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }

    pub(super) fn local(&self, index: usize) -> Result<StackSlot, String> {
        if index >= self.locals {
            return Err(err("local role not in frame"));
        }
        self.layout
            .slot(index)
            .map_err(|why| format!("O0 assembler local: {why:?}"))
    }

    pub(super) fn scratch(&self, index: usize) -> Result<StackSlot, String> {
        if index >= self.scratch {
            return Err(err("scratch role not in frame"));
        }
        self.layout
            .slot(self.locals + index)
            .map_err(|why| format!("O0 assembler scratch: {why:?}"))
    }

    pub(super) fn staging(&self, position: usize) -> Result<StackSlot, String> {
        if position >= self.staging {
            return Err(err("call staging word not in frame"));
        }
        self.layout
            .slot(self.locals + self.scratch + position)
            .map_err(|why| format!("O0 assembler staging: {why:?}"))
    }

    pub(super) fn local_words(&self) -> usize {
        self.locals
    }
    pub(super) fn scratch_words(&self) -> usize {
        self.scratch
    }
    pub(super) fn staging_words(&self) -> usize {
        self.staging
    }
    // One return address and one saved RBP are outside the reserved bank.
    pub(super) fn activation_bytes(&self) -> usize {
        self.layout.frame_bytes() as usize + 16
    }
}

/// Register ordinal intentionally does not define a second register enum.
/// Future assembler must supply its single machine register definition
/// and exact ordinal mapping: [RDI, RSI, RDX, RCX, R8, R9].
#[derive(Clone, Debug)]
pub(super) struct ArgumentPlan<'p> {
    pub(super) position: usize,
    pub(super) actual: &'p Expr,
    pub(super) formal: usize,
    pub(super) word: ScalarWord,
    pub(super) staged_in: StackSlot,
    pub(super) received_in: StackSlot,
}

/// Exact slot that the callee must write at its own entry before body
/// evaluation. This does not claim that a machine store already exists.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ParameterPlan {
    pub(super) position: usize,
    pub(super) local: usize,
    pub(super) word: ScalarWord,
    pub(super) received_in: StackSlot,
}

#[derive(Clone, Debug)]
pub(super) struct DirectSite<'p> {
    pub(super) caller: FunctionId,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) callee: FunctionId,
    pub(super) arguments: Vec<ArgumentPlan<'p>>,
    pub(super) destination: usize,
    pub(super) result: ScalarWord,
    pub(super) result_slot: StackSlot,
}

#[derive(Clone, Debug)]
struct Signature<'p> {
    source: &'p Function,
    metadata: SignatureMetadata,
}
impl<'p> Signature<'p> {
    fn new(source: &'p Function) -> Result<Self, String> {
        if !source.verified
            || !source.total
            || source.blocks.is_empty()
            || source.entry >= source.blocks.len()
            || source
                .requires
                .iter()
                .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
        {
            return Err(err("unverified/non-total or conditional direct function"));
        }
        // Deliberately conservative for the first direct-call extension:
        // helpers must also have only literal-true preconditions. A future
        // relaxation must bind an actual source precondition obligation to
        // each exact call and its whole-program proof, never assume it.
        first_word(&source.ret)?;
        for local in &source.locals {
            first_word(&local.ty)?;
        }
        let metadata = SignatureMetadata::from_function(source)?;
        Ok(Self { source, metadata })
    }
}

#[derive(Debug)]
struct Catalog<'p> {
    entry: FunctionId,
    signatures: Vec<Signature<'p>>,
    frames: Vec<FunctionFrame>,
    sites: Vec<DirectSite<'p>>,
    max_depth: usize,
    max_chain_bytes: usize,
}

fn visit(
    id: FunctionId,
    adjacency: &[BTreeSet<FunctionId>],
    frames: &[FunctionFrame],
    active: &mut BTreeSet<FunctionId>,
    finished: &mut BTreeMap<FunctionId, (usize, usize)>,
) -> Result<(usize, usize), String> {
    if let Some(&known) = finished.get(&id) {
        return Ok(known);
    }
    if active.len() >= MAX_DEPTH || !active.insert(id) {
        return Err(err("recursive or excessively deep stored call graph"));
    }
    let mut child_depth = 0;
    let mut child_bytes = 0;
    for &next in &adjacency[id.index()] {
        let (depth, bytes) = visit(next, adjacency, frames, active, finished)?;
        child_depth = child_depth.max(depth);
        child_bytes = child_bytes.max(bytes);
    }
    active.remove(&id);
    let depth = child_depth + 1;
    let bytes = frames[id.index()]
        .activation_bytes()
        .checked_add(child_bytes)
        .ok_or_else(|| err("call chain stack extent overflow"))?;
    if depth > MAX_DEPTH || bytes > MAX_CHAIN_BYTES {
        return Err(err("bounded call-chain stack budget exceeded"));
    }
    finished.insert(id, (depth, bytes));
    Ok((depth, bytes))
}

/// Plan one exact source catalog. Tests may call this private shape-only
/// helper on intentionally invalid raw MIR; the external metadata wrapper
/// requires a sealed VerifiedProgram, and remains non-admission.
fn catalog<'p>(program: &'p Program, scratch_words: &[usize]) -> Result<Catalog<'p>, String> {
    catalog_for(program, scratch_words, "main")
}
fn catalog_for<'p>(
    program: &'p Program,
    scratch_words: &[usize],
    entry: &str,
) -> Result<Catalog<'p>, String> {
    if program.functions.is_empty()
        || program.functions.len() > MAX_FUNCTIONS
        || scratch_words.len() != program.functions.len()
    {
        return Err(err("function count or scratch-plan binding differs"));
    }
    let mut ids = BTreeMap::new();
    let mut signatures = Vec::new();
    for (id, function) in program.functions.iter().enumerate() {
        if ids.insert(function.name.as_str(), FunctionId(id)).is_some() {
            return Err(err("duplicate exact source function identity"));
        }
        signatures.push(Signature::new(function)?);
    }
    let root = *ids
        .get(entry)
        .ok_or_else(|| err("missing unique selected entry"))?;
    if !signatures[root.index()].metadata.parameters().is_empty() {
        return Err(err("selected entry must have no arguments"));
    }

    let mut max_arity = vec![0; signatures.len()];
    let mut site_count = 0;
    let mut adjacency = vec![BTreeSet::new(); signatures.len()];
    // All stored call statements are scanned, including a verifier-excluded
    // basic block. Unreachable cannot grant an arbitrary callable target.
    for (caller, signature) in signatures.iter().enumerate() {
        for block in &signature.source.blocks {
            for statement in &block.statements {
                if let Statement::Call { function, args, .. } = statement {
                    let callee = *ids
                        .get(function.as_str())
                        .ok_or_else(|| err("call target not in exact source catalog"))?;
                    if callee == root {
                        return Err(err("selected entry is not a callable helper"));
                    }
                    let signature = &signatures[callee.index()].metadata;
                    if args.len() != signature.parameters().len() {
                        return Err(err("source call arity differs from formal IDs"));
                    }
                    max_arity[caller] = max_arity[caller].max(args.len());
                    adjacency[caller].insert(callee);
                    site_count += 1;
                    if site_count > MAX_CALL_SITES {
                        return Err(err("stored call-site budget exceeded"));
                    }
                }
            }
        }
    }

    let frames = signatures
        .iter()
        .enumerate()
        .map(|(i, f)| FunctionFrame::new(f.source.locals.len(), scratch_words[i], max_arity[i]))
        .collect::<Result<Vec<_>, _>>()?;
    let mut sites = Vec::new();
    for (caller, signature) in signatures.iter().enumerate() {
        let caller_id = FunctionId(caller);
        for (block, body) in signature.source.blocks.iter().enumerate() {
            for (statement, op) in body.statements.iter().enumerate() {
                let Statement::Call {
                    dest,
                    function,
                    args,
                } = op
                else {
                    continue;
                };
                let callee = *ids
                    .get(function.as_str())
                    .ok_or_else(|| err("call identity absent"))?;
                let formal = &signatures[callee.index()].metadata;
                let result = formal.result();
                let destination = signature
                    .source
                    .locals
                    .get(*dest)
                    .ok_or_else(|| err("call destination local absent"))?;
                if first_word(&destination.ty)? != result {
                    return Err(err("call destination type differs"));
                }
                let mut arguments = Vec::new();
                for (position, (actual, formal)) in args.iter().zip(formal.parameters()).enumerate()
                {
                    let word = first_word(&actual.ty)?;
                    if word != formal.word() {
                        return Err(err("actual argument word type differs from formal"));
                    }
                    arguments.push(ArgumentPlan {
                        position,
                        actual,
                        formal: formal.local(),
                        word,
                        staged_in: frames[caller].staging(position)?,
                        received_in: frames[callee.index()].local(formal.local())?,
                    });
                }
                sites.push(DirectSite {
                    caller: caller_id,
                    block,
                    statement,
                    callee,
                    arguments,
                    destination: *dest,
                    result,
                    result_slot: frames[caller].local(*dest)?,
                });
            }
        }
    }
    let mut finished = BTreeMap::new();
    let (max_depth, max_chain_bytes) = visit(
        root,
        &adjacency,
        &frames,
        &mut BTreeSet::new(),
        &mut finished,
    )?;
    // First extension emits no unrelated functions and admits no extra
    // exports or disconnected private helpers.
    if finished.len() != signatures.len() {
        return Err(err("stored source contains disconnected helper functions"));
    }
    Ok(Catalog {
        entry: root,
        signatures,
        frames,
        sites,
        max_depth,
        max_chain_bytes,
    })
}

#[derive(Debug)]
pub(super) struct DirectAbiPlan<'p> {
    proof: &'p VerifiedProgram,
    catalog: Catalog<'p>,
}
impl<'p> DirectAbiPlan<'p> {
    pub(super) fn from_proof(
        proof: &'p VerifiedProgram,
        scratch_words: &[usize],
    ) -> Result<Self, String> {
        // scratch_words comes from a future bounded expression planner.
        // This only checks its bank extent; it is not evidence that the
        // emitter uses those slots correctly. No native artifacts produced.
        Ok(Self {
            proof,
            catalog: catalog(proof.program(), scratch_words)?,
        })
    }

    pub(super) fn from_selected_proof(
        proof: &'p VerifiedProgram,
        scratch_words: &[usize],
        entry: &str,
    ) -> Result<Self, String> {
        rable_mir::freestanding_entry(proof.program(), entry)?;
        Ok(Self {
            proof,
            catalog: catalog_for(proof.program(), scratch_words, entry)?,
        })
    }

    pub(super) fn proof(&self) -> &'p VerifiedProgram {
        self.proof
    }
    pub(super) fn entry(&self) -> FunctionId {
        self.catalog.entry
    }
    pub(super) fn function_count(&self) -> usize {
        self.catalog.signatures.len()
    }
    pub(super) fn id_at(&self, index: usize) -> Option<FunctionId> {
        (index < self.catalog.signatures.len()).then_some(FunctionId(index))
    }
    pub(super) fn parameters(&self, id: FunctionId) -> Result<Vec<ParameterPlan>, String> {
        let signature = self
            .catalog
            .signatures
            .get(id.index())
            .ok_or_else(|| err("function ABI metadata absent"))?;
        let frame = self
            .catalog
            .frames
            .get(id.index())
            .ok_or_else(|| err("function ABI frame absent"))?;
        signature
            .metadata
            .parameters()
            .iter()
            .enumerate()
            .map(|(position, p)| {
                Ok(ParameterPlan {
                    position,
                    local: p.local(),
                    word: p.word(),
                    received_in: frame.local(p.local())?,
                })
            })
            .collect()
    }
    pub(super) fn function(&self, id: FunctionId) -> Option<&'p Function> {
        self.catalog.signatures.get(id.index()).map(|f| f.source)
    }
    pub(super) fn frame(&self, id: FunctionId) -> Option<&FunctionFrame> {
        self.catalog.frames.get(id.index())
    }
    pub(super) fn sites(&self) -> &[DirectSite<'p>] {
        &self.catalog.sites
    }
    pub(super) fn max_depth(&self) -> usize {
        self.catalog.max_depth
    }
    pub(super) fn max_chain_bytes(&self) -> usize {
        self.catalog.max_chain_bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::{BasicBlock, Local, Terminator};

    fn function(name: &str, ty: &[Ty], params: &[usize]) -> Function {
        Function {
            name: name.into(),
            locals: ty
                .iter()
                .enumerate()
                .map(|(i, t)| Local {
                    name: format!("local{i}"),
                    ty: t.clone(),
                    mutable: false,
                })
                .collect(),
            params: params.to_vec(),
            ret: Ty::U64,
            entry: 0,
            blocks: vec![BasicBlock {
                statements: vec![],
                terminator: Terminator::Return(Expr {
                    ty: Ty::U64,
                    kind: ExprKind::Int(42),
                }),
                invariants: vec![],
                decreases: None,
            }],
            requires: vec![],
            ensures: vec![],
            total: true,
            verified: true,
        }
    }
    fn direct(function: &str, dest: usize, args: Vec<Expr>) -> Statement {
        Statement::Call {
            function: function.into(),
            dest,
            args,
        }
    }
    fn word(ty: Ty, kind: ExprKind) -> Expr {
        Expr { ty, kind }
    }

    #[test]
    fn exact_source_indices_and_ordered_distinct_role_banks() {
        // Deliberately put main between two helpers; caller argument
        // positions and source parameter local IDs must not be conflated.
        let mut relay = function("relay", &[Ty::U64, Ty::Bool, Ty::U64], &[1, 0]);
        let mut main = function("main", &[Ty::U64, Ty::Bool], &[]);
        let leaf = function("leaf", &[Ty::U64], &[0]);
        relay.blocks[0]
            .statements
            .push(direct("leaf", 2, vec![word(Ty::U64, ExprKind::Local(0))]));
        main.blocks[0].statements.push(direct(
            "relay",
            0,
            vec![
                word(Ty::Bool, ExprKind::Bool(true)),
                word(Ty::U64, ExprKind::Int(42)),
            ],
        ));
        let p = Program {
            functions: vec![relay, main, leaf],
        };
        let c = catalog(&p, &[2, 1, 0]).unwrap();
        assert_eq!(c.entry.index(), 1);
        assert_eq!((c.max_depth, c.max_chain_bytes), (3, 160)); // 64 + 64 + 32 = 160.
        let outer = c.sites.iter().find(|s| s.caller == c.entry).unwrap();
        assert_eq!(outer.callee.index(), 0);
        assert_eq!((outer.block, outer.statement, outer.destination), (0, 0, 0));
        assert_eq!(outer.result, ScalarWord::U64);
        assert_eq!(outer.result_slot.displacement(), -8);
        let [a, b] = outer.arguments.as_slice() else {
            panic!("two exact arguments")
        };
        assert_eq!((a.position, a.formal, a.word), (0, 1, ScalarWord::Bool));
        assert_eq!((b.position, b.formal, b.word), (1, 0, ScalarWord::U64));
        assert_eq!(
            (a.staged_in.displacement(), b.staged_in.displacement()),
            (-32, -40)
        );
        assert_eq!(
            (a.received_in.displacement(), b.received_in.displacement()),
            (-16, -8)
        );
        assert!(std::ptr::eq(
            a.actual,
            if let Statement::Call { args, .. } = &p.functions[1].blocks[0].statements[0] {
                &args[0]
            } else {
                panic!("not call")
            }
        ));
        assert_eq!(c.frames[1].scratch(0).unwrap().displacement(), -24);
        assert!(c.frames[1].scratch(1).is_err());
    }

    #[test]
    fn metadata_rejects_bad_stored_sites_and_conditional_helpers() {
        let helper = function("leaf", &[Ty::U64], &[0]);
        let mut main = function("main", &[Ty::U64], &[]);
        main.blocks[0]
            .statements
            .push(direct("leaf", 0, vec![word(Ty::U64, ExprKind::Int(42))]));
        let p = Program {
            functions: vec![main, helper],
        };
        assert!(catalog(&p, &[0, 0]).is_ok());
        let mut bad = p.clone();
        bad.functions[1].blocks[0].statements.push(direct(
            "leaf",
            0,
            vec![word(Ty::U64, ExprKind::Local(0))],
        ));
        assert!(catalog(&bad, &[0, 0]).is_err());
        let mut bad = p.clone();
        bad.functions[0].blocks.push(BasicBlock {
            statements: vec![direct("foreign", 0, vec![])],
            terminator: Terminator::Unreachable,
            invariants: vec![],
            decreases: None,
        });
        assert!(catalog(&bad, &[0, 0]).is_err());
        let mut bad = p.clone();
        bad.functions[1]
            .requires
            .push(word(Ty::Bool, ExprKind::Bool(false)));
        assert!(catalog(&bad, &[0, 0]).is_err());
        let mut bad = p.clone();
        if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[0] {
            args[0] = word(Ty::Bool, ExprKind::Bool(true));
        }
        assert!(catalog(&bad, &[0, 0]).is_err());
        assert!(catalog(&p, &[256, 0]).is_err());
        let mut disconnected = p;
        disconnected.functions.push(function("unused", &[], &[]));
        assert!(catalog(&disconnected, &[0, 0, 0]).is_err());
    }

    #[test]
    fn sealed_source_metadata_not_emission_token() {
        let parsed = rable_syntax::parse(
            r#"
#[verified] #[total] fn id(input:u64)->u64 ensures {result==input} { return input; }
#[verified] #[total] fn main()->u64 ensures {result==42} { return id(42); }
"#,
        )
        .unwrap();
        let program = rable_mir::lower(&parsed).unwrap();
        let proof = rable_logic::verify(&program).verified.unwrap();
        let c = DirectAbiPlan::from_proof(&proof, &[1, 1]).unwrap();
        assert!(std::ptr::eq(c.proof(), &proof));
        assert_eq!(c.max_depth(), 2);
        assert!(c.max_chain_bytes() >= 32);
        assert_eq!(c.function(c.entry()).unwrap().name, "main");
        assert!(
            c.frame(c.entry())
                .unwrap()
                .layout()
                .frame_bytes()
                .is_multiple_of(16)
        );
        assert_eq!(c.sites().len(), 1);
        assert_eq!(c.function_count(), 2);
        let s = &c.sites()[0];
        let helper = c.id_at(s.callee.index()).unwrap();
        let params = c.parameters(helper).unwrap();
        let [formal] = params.as_slice() else {
            panic!("one exact formal expected")
        };
        assert_eq!(formal.position, 0);
        assert_eq!(formal.local, s.arguments[0].formal);
        assert_eq!(formal.word, s.arguments[0].word);
        assert_eq!(formal.received_in, s.arguments[0].received_in);
        let frame = c.frame(helper).unwrap();
        assert_eq!(
            frame.local_words(),
            c.function(helper).unwrap().locals.len()
        );
        assert_eq!(frame.scratch_words(), 1);
        assert_eq!(frame.staging_words(), 0);
        assert_eq!(
            frame.activation_bytes(),
            frame.layout().frame_bytes() as usize + 16
        );
        assert!(c.id_at(2).is_none());
    }
}

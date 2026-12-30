//! Own selected conditional file-prefix companion, restricted to the exact
//! two-function scalar graph sealed by PrivatePrefixAbi. No ordinary token
//! fabrication, fallback, external paths, or host execution.
use super::{
    asm::{Assembler, Condition as C, FrameLayout, FunctionId, Register as G, RelocatableFunction},
    file_prefix_lower::{PrefixPlan, Tail as FileTail, plan_file_prefix},
    object::SCALAR_WRAPPER_ID,
    reloc_object::{CallSite, Definition, Flavor, RelocObject, RelocText, Signature, Word},
    width_emit::Emitter,
    width_lower::{
        Action, Adjacent, GuardSite, Planner, Step, Tail, edges, validate_action_guards,
        validate_actions, word,
    },
    word_width::WordKind,
};
use rable_logic::file_prefix_composite::{PrivatePrefixAbi, VerifiedFilePrefixComposite};
use rable_mir::{BinOp, ExprKind, Function, Place, Statement, Terminator, Ty};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
type R<T> = Result<T, String>;
const SYMBOL: &str = "rable_entry_scalar";
fn err(s: &str) -> String {
    format!("private file-prefix companion: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
fn sig() -> Signature {
    Signature {
        params: vec![Word::U64; 3],
        result: Word::U8,
    }
}
fn max_guard(a: &mut Assembler, bound: u64, fail: super::asm::Label) -> R<()> {
    asm(a.mov_imm(G::Rcx, bound))?;
    asm(a.cmp(G::Rax, G::Rcx))?;
    asm(a.jcc(C::Above, fail))
}
fn domain(f: &Function) -> R<Vec<Option<u64>>> {
    // First scalar conditional subset: exact immutable used formal and total
    // unsigned bound, or literal true. Never simplify an unsupported requires.
    if f.params.len() != 3
        || f.ret != Ty::U8
        || f.params.iter().collect::<BTreeSet<_>>().len() != 3
        || f.params.iter().any(|&id| {
            f.locals
                .get(id)
                .is_none_or(|l| l.ty != Ty::U64 || l.mutable)
        })
    {
        return Err(err("exact selected file scalar signature differs"));
    }
    f.requires
        .iter()
        .map(|e| {
            if e.ty != Ty::Bool {
                return Err(err("source requires not Bool"));
            }
            match &e.kind {
                ExprKind::Bool(true) => Ok(None),
                ExprKind::Binary(BinOp::Le, l, r)
                    if l.ty == Ty::U64
                        && r.ty == Ty::U64
                        && l.kind == ExprKind::Local(f.params[2]) =>
                {
                    let ExprKind::Int(n) = r.kind else {
                        return Err(err("original bound not a literal"));
                    };
                    Ok(Some(u64::try_from(n).map_err(|_| {
                        err("original unsigned requires literal out of range")
                    })?))
                }
                _ => Err(err(
                    "source precondition outside first conditional file scalar subset",
                )),
            }
        })
        .collect()
}
#[derive(Debug)]
struct BodyBlock {
    steps: Vec<Step>,
    tail: Tail,
}
#[derive(Debug)]
struct HelperPlan<'a> {
    source: &'a Function,
    locals: Vec<WordKind>,
    scratch: usize,
    blocks: Vec<BodyBlock>,
    domain: Vec<Option<u64>>,
}
fn plan_helper<'a>(abi: &PrivatePrefixAbi<'a>) -> R<HelperPlan<'a>> {
    let source = abi.entries().helper;
    if !std::ptr::eq(source, &abi.program().functions[abi.helper_index()])
        || !source.verified
        || !source.total
        || source.blocks.is_empty()
        || source.blocks.len() > 256
        || source.entry >= source.blocks.len()
        || source.locals.len() > 256
    {
        return Err(err("exact conditional helper shape differs"));
    }
    let domain = domain(source)?;
    let locals = source
        .locals
        .iter()
        .map(|l| word(&l.ty))
        .collect::<R<Vec<_>>>()?;
    let mut p = Planner {
        locals: &locals,
        scratch: 0,
        actions: 0,
    };
    let mut blocks = vec![];
    let mut checks = BTreeSet::new();
    for (block, b) in source.blocks.iter().enumerate() {
        let dead = abi.block_unreachable(&source.name, block);
        let mut steps = vec![];
        let mut adjacent = None;
        for (statement, s) in b.statements.iter().enumerate() {
            p.actions = p
                .actions
                .checked_add(1)
                .filter(|&n| n <= 16384)
                .ok_or_else(|| err("conditional helper source extent"))?;
            match s {
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    if !checks.insert(*id) || (!dead && !abi.check_proved(&source.name, *id)) {
                        return Err(err("original conditional check not proved"));
                    }
                    let site = GuardSite {
                        block,
                        statement,
                        id: *id,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    steps.push(Step::Checked(site));
                }
                Statement::Assign {
                    place: Place::Local(local),
                    value,
                } => {
                    let k = word(&value.ty)?;
                    if locals.get(*local) != Some(&k) {
                        return Err(err("conditional source assignment kind"));
                    }
                    let bound = adjacent.take();
                    let mut ops = p.value(value, bound)?;
                    p.push(
                        &mut ops,
                        Action::Store {
                            local: *local,
                            kind: k,
                        },
                    )?;
                    validate_action_guards(&ops, bound.map(|a| a.site))?;
                    steps.push(Step::Assign(ops));
                }
                _ => {
                    return Err(err(
                        "conditional helper call/aggregate place outside scalar scope",
                    ));
                }
            }
        }
        let target = |n: usize| {
            if n < source.blocks.len() {
                Ok(n)
            } else {
                Err(err("conditional CFG target absent"))
            }
        };
        let tail = match &b.terminator {
            Terminator::Goto(n) => Tail::Jump(target(*n)?),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool => {
                let bound = adjacent.take();
                let ops = p.value(condition, bound)?;
                validate_action_guards(&ops, bound.map(|a| a.site))?;
                Tail::Branch {
                    condition: ops,
                    yes: target(*then_block)?,
                    no: target(*else_block)?,
                }
            }
            Terminator::Return(v) if v.ty == source.ret => {
                let bound = adjacent.take();
                let ops = p.value(v, bound)?;
                validate_action_guards(&ops, bound.map(|a| a.site))?;
                Tail::Return(ops)
            }
            Terminator::Unreachable if dead => Tail::Trap,
            _ => return Err(err("conditional helper source terminator unsupported")),
        };
        blocks.push(if dead {
            BodyBlock {
                steps: vec![],
                tail: Tail::Trap,
            }
        } else {
            BodyBlock { steps, tail }
        });
    }
    let scratch = p.scratch;
    if locals.len().checked_add(scratch).is_none_or(|n| n > 256) {
        return Err(err("conditional helper frame bound"));
    }
    let plan = HelperPlan {
        source,
        locals,
        scratch,
        blocks,
        domain,
    };
    validate_flow(&plan)?;
    Ok(plan)
}
fn validate_flow(p: &HelperPlan<'_>) -> R<()> {
    let n = p.blocks.len();
    let mut incoming = vec![0usize; n];
    for b in &p.blocks {
        for to in edges(&b.tail) {
            if !matches!(p.blocks[to].tail, Tail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[p.source.entry] != 0 || matches!(p.blocks[p.source.entry].tail, Tail::Trap) {
        return Err(err("conditional helper invalid live entry"));
    }
    let mut states = vec![None; n];
    states[p.source.entry] = Some(p.source.params.iter().copied().collect::<BTreeSet<_>>());
    let mut queue = VecDeque::from([p.source.entry]);
    let mut visited = 0;
    while let Some(b) = queue.pop_front() {
        let mut state = states[b]
            .take()
            .ok_or_else(|| err("conditional helper missing initialized flow"))?;
        visited += 1;
        for step in &p.blocks[b].steps {
            if let Step::Assign(ops) = step {
                validate_actions(&p.locals, p.scratch, ops, &mut state)?;
            }
        }
        match &p.blocks[b].tail {
            Tail::Return(ops) => {
                if validate_actions(&p.locals, p.scratch, ops, &mut state)? != word(&Ty::U8)? {
                    return Err(err("conditional helper return kind"));
                }
            }
            Tail::Branch { condition, .. }
                if validate_actions(&p.locals, p.scratch, condition, &mut state)?
                    != WordKind::Bool =>
            {
                return Err(err("conditional helper branch kind"));
            }
            _ => {}
        }
        for to in edges(&p.blocks[b].tail) {
            if matches!(p.blocks[to].tail, Tail::Trap) {
                continue;
            }
            if let Some(s) = &mut states[to] {
                s.retain(|i| state.contains(i));
            } else {
                states[to] = Some(state.clone());
            }
            incoming[to] = incoming[to]
                .checked_sub(1)
                .ok_or_else(|| err("conditional CFG predecessor count"))?;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != p.blocks
            .iter()
            .filter(|b| !matches!(b.tail, Tail::Trap))
            .count()
    {
        return Err(err("conditional helper cyclic/disconnected live CFG"));
    }
    Ok(())
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct DomainGuard {
    index: usize,
    bound: Option<u64>,
    start: usize,
    end: usize,
    branch: Option<usize>,
}
fn helper(
    abi: &PrivatePrefixAbi<'_>,
    p: &HelperPlan<'_>,
) -> R<(RelocatableFunction, Vec<DomainGuard>)> {
    let frame = asm(FrameLayout::new(p.locals.len() + p.scratch))?;
    let mut e = Emitter::dense_prefix(abi, &p.source.name, &p.locals, p.scratch, frame)?;
    let labels = (0..p.blocks.len())
        .map(|_| asm(e.a.new_label()))
        .collect::<R<Vec<_>>>()?;
    asm(e.a.prologue(frame))?;
    for (position, &local) in p.source.params.iter().enumerate() {
        asm(e
            .a
            .store(asm(frame.slot(local))?, asm(G::sysv_argument(position))?))?;
    }
    let mut guards = vec![];
    for (index, &bound) in p.domain.iter().enumerate() {
        let start = e.a.position();
        let branch = if let Some(limit) = bound {
            let trap = e.guard_trap_label()?;
            asm(e.a.load(G::Rax, asm(frame.slot(p.source.params[2]))?))?;
            max_guard(&mut e.a, limit, trap)?;
            Some(e.a.position() - 6)
        } else {
            None
        };
        guards.push(DomainGuard {
            index,
            bound,
            start,
            end: e.a.position(),
            branch,
        });
    }
    asm(e.a.jmp(labels[p.source.entry]))?;
    for (block, b) in p.blocks.iter().enumerate() {
        asm(e.a.bind(labels[block]))?;
        let mut adjacent = None;
        for (statement, s) in b.steps.iter().enumerate() {
            match s {
                Step::Checked(site) => {
                    if (site.block, site.statement) != (block, statement)
                        || !abi.check_proved(&p.source.name, site.id)
                    {
                        return Err(err("conditional helper retained check differs"));
                    }
                    adjacent = Some(*site);
                    e.check_site(*site)?;
                }
                Step::Assign(ops) => e.actions(ops, adjacent.take())?,
            }
        }
        match &b.tail {
            Tail::Return(ops) => {
                e.actions(ops, adjacent.take())?;
                asm(e.a.epilogue())?;
            }
            Tail::Jump(n) => asm(e.a.jmp(labels[*n]))?,
            Tail::Branch { condition, yes, no } => {
                e.actions(condition, adjacent.take())?;
                asm(e.a.test(G::Rax, G::Rax))?;
                asm(e.a.jcc(C::Ne, labels[*yes]))?;
                asm(e.a.jmp(labels[*no]))?;
            }
            Tail::Trap => {
                if !abi.block_unreachable(&p.source.name, block) {
                    return Err(err("conditional helper trap not proof-dead"));
                }
                asm(e.a.trap())?;
            }
        }
    }
    if let Some(trap) = e.trap {
        asm(e.a.bind(trap))?;
        let offset = e.a.position();
        asm(e.a.trap())?;
        let f = asm(e.a.finish_relocatable(FunctionId::new(abi.helper_index())))?;
        for g in &guards {
            if let Some(branch) = g.branch {
                check_guard(f.bytes(), branch, offset)?;
            }
        }
        Ok((f, guards))
    } else {
        if guards.iter().any(|g| g.branch.is_some()) {
            return Err(err("conditional helper guard lost trap"));
        }
        Ok((
            asm(e.a.finish_relocatable(FunctionId::new(abi.helper_index())))?,
            guards,
        ))
    }
}
fn check_guard(text: &[u8], branch: usize, target: usize) -> R<()> {
    let b = text
        .get(branch..branch + 6)
        .ok_or_else(|| err("full used guard outside function"))?;
    if b[..2] != [0x0f, 0x87]
        || branch as i64 + 6 + i64::from(i32::from_le_bytes(b[2..6].try_into().unwrap()))
            != target as i64
    {
        return Err(err("actual unsigned domain guard target differs"));
    }
    Ok(())
}
fn source_wrapper(abi: &PrivatePrefixAbi<'_>) -> R<RelocatableFunction> {
    let f = abi.entries().wrapper;
    if !std::ptr::eq(f, &abi.program().functions[abi.wrapper_index()])
        || domain(f)? != [Some(abi.limit())]
        || f.entry != 0
        || f.blocks.len() != 1
        || f.locals.len() != 7
    {
        return Err(err("exact private wrapper shape/domain differs"));
    }
    let frame = asm(FrameLayout::new(f.locals.len()))?;
    let mut a = Assembler::new();
    let trap = asm(a.new_label())?;
    asm(a.prologue(frame))?;
    for (position, &local) in f.params.iter().enumerate() {
        asm(a.store(asm(frame.slot(local))?, asm(G::sysv_argument(position))?))?;
    }
    asm(a.load(G::Rax, asm(frame.slot(f.params[2]))?))?;
    max_guard(&mut a, abi.limit(), trap)?;
    let guard = a.position() - 6;
    let mut copies = vec![];
    for (&param, s) in f.params.iter().zip(&f.blocks[0].statements[..3]) {
        let Statement::Assign {
            place: Place::Local(local),
            value,
        } = s
        else {
            return Err(err("exact private wrapper ordered copy absent"));
        };
        if value.ty != Ty::U64
            || value.kind != ExprKind::Local(param)
            || f.locals
                .get(*local)
                .is_none_or(|l| l.ty != Ty::U64 || l.mutable)
            || copies.contains(local)
        {
            return Err(err("exact private wrapper source copy differs"));
        }
        asm(a.load(G::Rax, asm(frame.slot(param))?))?;
        asm(a.store(asm(frame.slot(*local))?, G::Rax))?;
        copies.push(*local);
    }
    let Statement::Call {
        function,
        args,
        dest,
    } = &f.blocks[0].statements[3]
    else {
        return Err(err("original exact private analyzer call absent"));
    };
    if function != &abi.entries().helper.name
        || args.len() != 3
        || !args
            .iter()
            .zip(&copies)
            .all(|(v, &id)| v.ty == Ty::U64 && v.kind == ExprKind::Local(id))
        || f.locals[*dest].ty != Ty::U8
        || !matches!(&f.blocks[0].terminator,Terminator::Return(v) if v.ty==Ty::U8&&v.kind==ExprKind::Local(*dest))
    {
        return Err(err("original exact private analyzer call/return differs"));
    }
    for (position, local) in copies.into_iter().enumerate() {
        asm(a.load(asm(G::sysv_argument(position))?, asm(frame.slot(local))?))?;
    }
    asm(a.call_local(FunctionId::new(abi.helper_index())))?;
    asm(a.store(asm(frame.slot(*dest))?, G::Rax))?;
    asm(a.load(G::Rax, asm(frame.slot(*dest))?))?;
    asm(a.epilogue())?;
    asm(a.bind(trap))?;
    let target = a.position();
    asm(a.trap())?;
    let r = asm(a.finish_relocatable(FunctionId::new(abi.wrapper_index())))?;
    check_guard(r.bytes(), guard, target)?;
    Ok(r)
}
fn outer(abi: &PrivatePrefixAbi<'_>) -> R<RelocatableFunction> {
    let frame = asm(FrameLayout::new(3))?;
    let mut a = Assembler::new();
    let invalid = asm(a.new_label())?;
    let trap = asm(a.new_label())?;
    asm(a.prologue(frame))?;
    for position in 0..3 {
        asm(a.store(asm(frame.slot(position))?, asm(G::sysv_argument(position))?))?;
    }
    asm(a.load(G::Rax, asm(frame.slot(2))?))?;
    max_guard(&mut a, abi.limit(), invalid)?;
    let guard = a.position() - 6;
    for position in 0..3 {
        asm(a.load(asm(G::sysv_argument(position))?, asm(frame.slot(position))?))?;
    }
    asm(a.call_local(FunctionId::new(abi.wrapper_index())))?;
    max_guard(&mut a, 127, trap)?;
    asm(a.mov_reg(G::Rdx, G::Rax))?;
    asm(a.mov_imm(G::Rax, 0))?;
    asm(a.epilogue())?;
    asm(a.bind(invalid))?;
    let target = a.position();
    asm(a.mov_imm(G::Rax, 0))?;
    asm(a.mov_reg(G::Rdx, G::Rax))?;
    asm(a.mov_imm(G::Rax, 1))?;
    asm(a.epilogue())?;
    asm(a.bind(trap))?;
    asm(a.trap())?;
    let r = asm(a.finish_relocatable(FunctionId::new(SCALAR_WRAPPER_ID)))?;
    check_guard(r.bytes(), guard, target)?;
    Ok(r)
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    selected: usize,
    helper: usize,
    limit: u64,
    ready: usize,
    text: Vec<u8>,
    defs: Vec<Definition>,
    calls: Vec<CallSite>,
    expected: BTreeMap<String, Vec<String>>,
    guards: Vec<DomainGuard>,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.defs,
            imports: &[],
            calls: &self.calls,
            flavor: Flavor::CheckedScalarClosure {
                wrapper_id: SCALAR_WRAPPER_ID,
                source_id: self.selected,
            },
        }
    }
}
fn project(plan: &PrefixPlan<'_>) -> R<Projection> {
    let abi = plan.callback();
    let selected = abi.wrapper_index();
    let helper_id = abi.helper_index();
    if plan.closure() != &[selected, helper_id].into()
        || selected >= SCALAR_WRAPPER_ID
        || helper_id >= SCALAR_WRAPPER_ID
    {
        return Err(err("exact conditional scalar closure differs"));
    }
    let ready = plan.source().cutpoints.ready;
    let FileTail::Ready(binding) = plan.blocks()[ready].tail else {
        return Err(err("exact original Ready site absent"));
    };
    if binding.wrapper != selected || binding.limit != abi.limit() {
        return Err(err("exact Ready callback identity differs"));
    }
    let p = plan_helper(abi)?;
    let (body, guards) = helper(abi, &p)?;
    let outer = outer(abi)?;
    let wrapper = source_wrapper(abi)?;
    if !body.call_sites().is_empty()
        || outer.call_sites().len() != 1
        || wrapper.call_sites().len() != 1
    {
        return Err(err("actual conditional callback call closure differs"));
    }
    let mut projection = Projection {
        selected,
        helper: helper_id,
        limit: abi.limit(),
        ready,
        text: vec![],
        defs: vec![],
        calls: vec![],
        expected: BTreeMap::new(),
        guards,
    };
    for (f, target, statement) in [
        (outer, Some(selected), 0),
        (wrapper, Some(helper_id), 3),
        (body, None, 0),
    ] {
        let id = f.identity().index();
        let start = projection.text.len();
        let name = if id == SCALAR_WRAPPER_ID {
            SYMBOL.into()
        } else {
            format!("rable_fn_{id}")
        };
        let calls = if let Some(callee) = target {
            let [c] = f.call_sites() else {
                return Err(err("exact actual E8 missing"));
            };
            if c.target.index() != callee
                || f.bytes().get(c.opcode_offset..c.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("exact actual source call differs"));
            }
            projection.calls.push(CallSite {
                caller: id,
                block: 0,
                statement,
                callee,
                opcode_offset: start + c.opcode_offset,
                next_offset: start + c.return_offset,
                signature: sig(),
            });
            vec![format!("rable_fn_{callee}")]
        } else {
            vec![]
        };
        projection.expected.insert(name, calls);
        projection.text.extend(f.bytes());
        projection.defs.push(Definition {
            id,
            start,
            end: projection.text.len(),
            signature: sig(),
            export: id == SCALAR_WRAPPER_ID,
        });
        if f.frame().frame_bytes() > 4096 {
            return Err(err("conditional callback bounded frame extent"));
        }
    }
    Ok(projection)
}
#[derive(Debug)]
pub(crate) struct Candidate<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    projection: Projection,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    pub(crate) fn build(proof: &'p VerifiedFilePrefixComposite) -> R<Self> {
        let plan = plan_file_prefix(proof)?;
        let projection = project(&plan)?;
        let object = RelocObject::new(projection.input())?;
        crate::freestanding::validate_scalar(object.bytes())?;
        Ok(Self {
            proof,
            projection,
            object,
        })
    }
    pub(crate) fn selected(&self) -> usize {
        self.projection.selected
    }
    pub(crate) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(crate) fn check(&self, proof: &VerifiedFilePrefixComposite) -> R<()> {
        if !std::ptr::eq(self.proof, proof)
            || self.projection != project(&plan_file_prefix(proof)?)?
        {
            return Err(err("original retained conditional proof differs"));
        }
        self.object.check_binding(self.projection.input())
    }
    pub(crate) fn audit_linked_image(
        &self,
        proof: &VerifiedFilePrefixComposite,
        image: &[u8],
    ) -> R<()> {
        self.check(proof)?;
        self.bind_linked_image(image)
    }

    fn bind_linked_image(&self, image: &[u8]) -> R<()> {
        crate::ordinary_text_binding::bind_ordinary_functions(
            self.object(),
            image,
            &self.projection.expected,
            &[SYMBOL.to_owned()].into(),
        )
    }

    #[cfg(feature = "own-o0-prefix-model")]
    pub(super) fn prepare_linked_image<'a>(
        &'a self,
        proof: &VerifiedFilePrefixComposite,
    ) -> R<PreparedCompanion<'a, 'p>> {
        self.check(proof)?;
        Ok(PreparedCompanion { candidate: self })
    }
}

/// A checked borrow of the exact source-bound companion, not a certificate
/// for any linked image. Every image still receives the independent text and
/// direct-call relocation audit against the original retained object.
#[cfg(feature = "own-o0-prefix-model")]
pub(super) struct PreparedCompanion<'a, 'p> {
    candidate: &'a Candidate<'p>,
}

#[cfg(feature = "own-o0-prefix-model")]
impl PreparedCompanion<'_, '_> {
    pub(super) fn audit_linked_image(&self, image: &[u8]) -> R<()> {
        self.candidate.bind_linked_image(image)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    use rable_semantics::model_linux_elf;
    const ACQUIRE: &str =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    const ENTRY: &str =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
    fn proof(n: u64) -> VerifiedFilePrefixComposite {
        let source = format!("{ACQUIRE}\n{ENTRY}")
            .replace("\r\n", "\n")
            .replace(
                "vec_try_reserve(&mut main_bytes, 16)",
                &format!("vec_try_reserve(&mut main_bytes, {n})"),
            )
            .replace("total < 16", &format!("total < {n}"))
            .replace("total <= 16", &format!("total <= {n}"))
            .replace(
                "proof_cap(&main_bytes) == 16",
                &format!("proof_cap(&main_bytes) == {n}"),
            )
            .replace("16 - total", &format!("{n} - total"))
            .replace("total == 16", &format!("total == {n}"));
        verify_file_prefix_composite(
            &check_file_prefix_composite_source(&rable_syntax::parse(&source).unwrap()).unwrap(),
        )
        .unwrap()
    }
    #[test]
    fn original_conditional_prefix_object_and_model_no_host() {
        use object_reader::{Object, ObjectSection, read::elf::ElfFile64};
        for n in [0, 1, 16] {
            let p = proof(n);
            let c = Candidate::build(&p).unwrap();
            c.check(&p).unwrap();
            assert_eq!(c.selected(), p.private_abi().unwrap().wrapper_index());
            let object = ElfFile64::<object_reader::Endianness>::parse(c.object()).unwrap();
            let mut text = object
                .section_by_name(".text")
                .unwrap()
                .data()
                .unwrap()
                .to_vec();
            assert_eq!(text, c.projection.text);
            for call in &c.projection.calls {
                let target = c
                    .projection
                    .defs
                    .iter()
                    .find(|f| f.id == call.callee)
                    .unwrap()
                    .start;
                let disp = i32::try_from(target as i64 - call.next_offset as i64).unwrap();
                text[call.opcode_offset + 1..call.next_offset].copy_from_slice(&disp.to_le_bytes());
            }
            for used in 0..=17 {
                for (lo, hi) in [(0, 0), (0, 1), (u64::MAX, 0), (u64::MAX, u64::MAX)] {
                    let (status, value) = if used <= n {
                        (
                            0,
                            u64::from(
                                p.continuation()
                                    .interpret_words(lo, hi, used)
                                    .unwrap()
                                    .value(),
                            ),
                        )
                    } else {
                        (1, 0)
                    };
                    let m = model_linux_elf(
                        &super::super::scalar_object::model_image(&text, &[lo, hi, used], status)
                            .unwrap(),
                        100_000,
                    )
                    .unwrap();
                    assert_eq!(m.exit_arg, value);
                }
            }
            // Checked invalid extent must never execute original source wrapper.
            let start = c
                .projection
                .defs
                .iter()
                .find(|d| d.id == c.selected())
                .unwrap()
                .start;
            let mut poison = text.clone();
            poison[start..start + 2].copy_from_slice(&[0x0f, 0x0b]);
            let m = model_linux_elf(
                &super::super::scalar_object::model_image(&poison, &[0, 0, u64::MAX], 1).unwrap(),
                100_000,
            )
            .unwrap();
            assert_eq!(m.exit_arg, 0);
            assert!(c.check(&proof(n)).is_err());
            assert!(c.audit_linked_image(&p, c.object()).is_err());
        }
    }
}

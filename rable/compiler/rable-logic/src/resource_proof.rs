//! Separate compositional proof of typed abstract resource programs.
//! No host operations, native admission, source lowering or pure-MIR token.
use crate::solver::{self, Answer};
use rable_mir::BinOp;
use rable_mir::byte_buffer::Operand;
use rable_mir::resource_program::{
    self, CallArg, CallDest, ContractExpr, Diagnostic, LocalKind, MAX_CAPACITY, ParamMode,
    ResourceBounds, ResourceExit, ResourceFunction, ResourceOp, ResourceProgram, ResultMode,
    ReturnOrigin, ScalarType as T,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

mod terms;
use terms::{
    Buffer, ContractEnv, PREFIX_CELLS, ResultSnapshot, Scalar, charge, conjunction, evaluate, fit,
    ite, math_binary, not,
};

const MAX_QUERY: usize = 2 * 1024 * 1024;
const MAX_QUERIES: usize = 2048;
const MAX_VARS: usize = 4096;
const MAX_VISITS: usize = 2048;
const MAX_PROOF_WORK: usize = 65_536;
type Checked<TValue> = Result<TValue, String>;
type Identity = u64;

#[derive(Debug)]
pub enum ResourceProofError {
    Structural(Diagnostic),
    /// Includes unsupported, incomplete, or SAT candidate countermodels
    /// that have not been independently replayed as actual entry executions.
    Unknown {
        function: usize,
        obligation: String,
    },
}

#[derive(Debug)]
pub struct VerifiedResourceProgram {
    program: ResourceProgram,
    bounds: Vec<ResourceBounds>,
    proof_queries: usize,
}
impl VerifiedResourceProgram {
    pub fn program(&self) -> &ResourceProgram {
        &self.program
    }
    pub fn bounds(&self) -> &[ResourceBounds] {
        &self.bounds
    }
    pub fn proof_queries(&self) -> usize {
        self.proof_queries
    }
}

#[derive(Clone, Debug)]
enum Slot {
    Scalar(Scalar),
    Owner(Identity),
    Borrow { identity: Identity, exclusive: bool },
}
#[derive(Clone)]
struct State {
    slots: Vec<Option<Slot>>,
    heap: BTreeMap<Identity, Buffer>,
    next_id: Identity,
    assumptions: Vec<String>,
}
impl State {
    fn new(n: usize) -> Self {
        Self {
            slots: vec![None; n],
            heap: BTreeMap::new(),
            next_id: 0,
            assumptions: vec![],
        }
    }
    fn scalar(&self, op: Operand) -> Checked<Scalar> {
        if let Some(v) = Scalar::literal(op) {
            return Ok(v);
        }
        let Operand::Local(id) = op else {
            return Err("invalid resource scalar".into());
        };
        match self.slots.get(id).and_then(Option::as_ref) {
            Some(Slot::Scalar(v)) => Ok(v.clone()),
            _ => Err("uninitialized/non-scalar resource operand".into()),
        }
    }
    fn write_scalar(&mut self, f: &ResourceFunction, id: usize, value: Scalar) -> Checked<()> {
        if f.locals.get(id).map(|l| &l.kind) != Some(&LocalKind::Scalar(value.ty)) {
            return Err("resource scalar destination mismatch".into());
        }
        if !f.locals[id].mutable && self.slots[id].is_some() {
            return Err("immutable resource scalar already initialized".into());
        }
        self.slots[id] = Some(Slot::Scalar(value));
        Ok(())
    }
    fn owned(&self, local: usize) -> Checked<Identity> {
        match self.slots.get(local).and_then(Option::as_ref) {
            Some(Slot::Owner(id)) if self.heap.contains_key(id) => Ok(*id),
            _ => Err("resource owner is not live".into()),
        }
    }
    fn resource(&self, f: &ResourceFunction, local: usize, mutate: bool) -> Checked<Identity> {
        let decl = f.locals.get(local).ok_or("invalid resource place")?;
        let id = match self.slots.get(local).and_then(Option::as_ref) {
            Some(Slot::Owner(id)) if decl.kind == LocalKind::Owner && (!mutate || decl.mutable) => {
                *id
            }
            Some(Slot::Borrow {
                identity,
                exclusive,
            }) if ((*exclusive && decl.kind == LocalKind::Exclusive)
                || (!*exclusive && decl.kind == LocalKind::Shared && !mutate)) =>
            {
                *identity
            }
            _ => return Err("invalid resource access permission".into()),
        };
        if !self.heap.contains_key(&id) {
            return Err("resource identity retired".into());
        }
        Ok(id)
    }
    fn buffer(&self, id: Identity) -> Checked<&Buffer> {
        self.heap.get(&id).ok_or("resource identity retired".into())
    }
    fn allocate(&mut self, buffer: Buffer) -> Checked<Identity> {
        let id = self.next_id;
        self.next_id = id.checked_add(1).ok_or("resource identity exhaustion")?;
        if self.heap.insert(id, buffer).is_some() {
            return Err("resource identity collision".into());
        }
        Ok(id)
    }
    fn install(&mut self, f: &ResourceFunction, local: usize, id: Identity) -> Checked<()> {
        if f.locals.get(local).map(|l| &l.kind) != Some(&LocalKind::Owner)
            || self.slots.get(local).is_none_or(Option::is_some)
            || !self.heap.contains_key(&id)
        {
            return Err("resource owner destination is not vacant".into());
        }
        self.slots[local] = Some(Slot::Owner(id));
        Ok(())
    }
}

struct Context {
    vars: Vec<T>,
    queries: usize,
    work: usize,
}
impl Context {
    fn new() -> Self {
        Self {
            vars: vec![],
            queries: 0,
            work: MAX_PROOF_WORK,
        }
    }
    fn fresh(&mut self, ty: T) -> Checked<Scalar> {
        charge(&mut self.work, 1)?;
        if self.vars.len() >= MAX_VARS {
            return Err("resource symbolic variable limit".into());
        }
        let name = format!("h{}", self.vars.len());
        self.vars.push(ty);
        Scalar::new(ty, name)
    }
    fn arbitrary_buffer(&mut self, s: &mut State) -> Checked<Buffer> {
        let len = self.fresh(T::U64)?;
        let cap = self.fresh(T::U64)?;
        let mut bytes = Vec::with_capacity(PREFIX_CELLS);
        for _ in 0..PREFIX_CELLS {
            bytes.push(self.fresh(T::U8)?);
        }
        let b = Buffer { len, cap, bytes };
        s.assumptions.push(b.invariant()?);
        Ok(b)
    }
    fn query(&mut self, s: &State, extra: &str) -> Checked<bool> {
        self.queries += 1;
        if self.queries > MAX_QUERIES {
            return Err("resource verification query budget exhausted".into());
        }
        let mut script = String::from("(set-option :timeout 2500)\n(set-option :rlimit 1500000)\n");
        for (i, t) in self.vars.iter().enumerate() {
            writeln!(
                script,
                "(declare-const h{i} {})",
                if *t == T::Bool { "Bool" } else { "Int" }
            )
            .unwrap();
        }
        for (i, t) in self.vars.iter().enumerate() {
            if *t != T::Bool {
                let v = Scalar {
                    ty: *t,
                    text: format!("h{i}"),
                };
                writeln!(script, "(assert {})", fit(&v)?).unwrap();
            }
        }
        for a in s
            .assumptions
            .iter()
            .map(String::as_str)
            .chain(std::iter::once(extra))
        {
            if script
                .len()
                .checked_add(a.len() + 20)
                .is_none_or(|n| n > MAX_QUERY)
            {
                return Err("resource SMT query size limit".into());
            }
            writeln!(script, "(assert {a})").unwrap();
        }
        script.push_str("(check-sat)\n");
        match solver::solve(&script, &[], |_| {}) {
            Answer::Unsat => Ok(false),
            Answer::Sat(_) => Ok(true),
            Answer::Unknown(reason) => Err(format!("resource solver inconclusive: {reason}")),
        }
    }
    fn prove(&mut self, s: &State, goal: &str, why: &str) -> Checked<()> {
        charge(&mut self.work, 1)?;
        if goal == "true" || s.assumptions.iter().any(|a| a == goal) {
            return Ok(());
        }
        if self.query(s, &format!("(not {goal})"))? {
            // Do not call a SAT abstraction a concrete witness before
            // independently replaying its entry values and choices.
            return Err(format!(
                "{why}: unproved (candidate countermodel; no concrete replay)"
            ));
        }
        Ok(())
    }
    fn feasible(&mut self, s: &State) -> Checked<bool> {
        self.query(s, "true")
    }
    fn compact(&mut self, s: &mut State, v: Scalar) -> Checked<Scalar> {
        // Only compact values already established in their declared width,
        // or built from bounded typed values by exact conditional selection.
        if v.text.len() <= 1024 {
            return Ok(v);
        }
        let name = self.fresh(v.ty)?;
        s.assumptions.push(format!("(= {} {})", name.text, v.text));
        Ok(name)
    }
    fn ensure_buffer(&mut self, s: &mut State, id: Identity, why: &str) -> Checked<()> {
        let invariant = s.buffer(id)?.invariant()?;
        self.prove(s, &invariant, why)?;
        s.assumptions.push(invariant);
        Ok(())
    }
    fn require_contract(
        &mut self,
        s: &mut State,
        env: &ContractEnv,
        expr: &ContractExpr,
        why: &str,
        assume_value: bool,
    ) -> Checked<()> {
        let evaluated = evaluate(env, expr, &mut self.work)?;
        evaluated.value.check(T::Bool)?;
        self.prove(
            s,
            &conjunction(&evaluated.guards)?,
            &format!("{why}: definedness"),
        )?;
        if !assume_value {
            self.prove(s, &evaluated.value.text, why)?;
        }
        s.assumptions.push(evaluated.value.text);
        Ok(())
    }
    fn assume_summary(
        &mut self,
        s: &mut State,
        env: &ContractEnv,
        expr: &ContractExpr,
    ) -> Checked<()> {
        // Called only for a body already proved, with the exact current and
        // entry snapshots, footprint and provenance substituted. The callee
        // proof established definedness at every ordinary return.
        let evaluated = evaluate(env, expr, &mut self.work)?;
        evaluated.value.check(T::Bool)?;
        s.assumptions.extend(evaluated.guards);
        s.assumptions.push(evaluated.value.text);
        Ok(())
    }
}

struct Entry {
    env: ContractEnv,
    ids: Vec<Option<Identity>>,
    high_water: Identity,
}
fn enter(f: &ResourceFunction, c: &mut Context) -> Checked<(State, Entry)> {
    let n = f.locals.len();
    let mut s = State::new(n);
    let mut env = ContractEnv::new(n);
    let mut ids = vec![None; n];
    for p in &f.params {
        match p.mode {
            ParamMode::Scalar(ty) => {
                let v = c.fresh(ty)?;
                s.write_scalar(f, p.local, v.clone())?;
                env.current_scalar[p.local] = Some(v.clone());
                env.old_scalar[p.local] = Some(v);
            }
            ParamMode::Take | ParamMode::Share | ParamMode::Mut => {
                let b = c.arbitrary_buffer(&mut s)?;
                let id = s.allocate(b.clone())?;
                ids[p.local] = Some(id);
                s.slots[p.local] = Some(match p.mode {
                    ParamMode::Take => Slot::Owner(id),
                    ParamMode::Share => Slot::Borrow {
                        identity: id,
                        exclusive: false,
                    },
                    ParamMode::Mut => Slot::Borrow {
                        identity: id,
                        exclusive: true,
                    },
                    _ => return Err("invalid resource parameter mode".into()),
                });
                // Universal, potentially independent shared input sequences
                // overapproximate same-origin shared aliases. No inequality
                // of their identities is exposed to contracts, and no
                // shared input is mutated. Actual call substitution uses
                // coherent identical snapshots for shared aliases.
                env.current_owner[p.local] = Some(b.clone());
                env.old_owner[p.local] = Some(b);
            }
        }
    }
    for (i, req) in f.requires.iter().enumerate() {
        c.require_contract(&mut s, &env, req, &format!("entry requires[{i}]"), true)?;
    }
    if !c.feasible(&s)? {
        return Err("contradictory resource entry preconditions".into());
    }
    let high_water = s.next_id;
    Ok((
        s,
        Entry {
            env,
            ids,
            high_water,
        },
    ))
}

fn call(
    program: &ResourceProgram,
    caller: &ResourceFunction,
    c: &mut Context,
    s: &mut State,
    op: &ResourceOp,
    admitted: &BTreeSet<usize>,
    site: &str,
) -> Checked<()> {
    let ResourceOp::Call {
        callee: callee_idx,
        args,
        dest,
    } = op
    else {
        return Err("expected resource call".into());
    };
    let callee_idx = *callee_idx;
    if !admitted.contains(&callee_idx) {
        return Err("resource callee not verified".into());
    }
    let f = program
        .functions
        .get(callee_idx)
        .ok_or("missing resource callee")?;
    if args.len() != f.params.len() {
        return Err("resource call arity mismatch".into());
    }
    let n = f.locals.len();
    let mut env = ContractEnv::new(n);
    let mut identities = vec![None; n];
    let mut taken = vec![];
    let mut origins = BTreeMap::<Identity, ParamMode>::new();
    for (arg, param) in args.iter().zip(&f.params) {
        let id = match (arg, param.mode) {
            (CallArg::Scalar(x), ParamMode::Scalar(ty)) => {
                let v = s.scalar(*x)?;
                v.check(ty)?;
                env.old_scalar[param.local] = Some(v.clone());
                env.current_scalar[param.local] = Some(v);
                continue;
            }
            (CallArg::Take(local), ParamMode::Take) => {
                let id = s.owned(*local)?;
                s.slots[*local] = None;
                taken.push(id);
                id
            }
            (CallArg::Share(local), ParamMode::Share) => s.owned(*local)?,
            (CallArg::Mut(local), ParamMode::Mut) => {
                if !caller.locals.get(*local).is_some_and(|l| l.mutable) {
                    return Err("exclusive resource call requires mutable actual".into());
                }
                s.owned(*local)?
            }
            _ => return Err("resource call mode mismatch".into()),
        };
        if let Some(prior) = origins.insert(id, param.mode)
            && (prior != ParamMode::Share || param.mode != ParamMode::Share)
        {
            return Err("resource call aliases taken/exclusive origin".into());
        }
        identities[param.local] = Some(id);
        let b = s.buffer(id)?.clone();
        env.old_owner[param.local] = Some(b.clone());
        env.current_owner[param.local] = Some(b);
    }
    for (i, req) in f.requires.iter().enumerate() {
        c.require_contract(
            s,
            &env,
            req,
            &format!("{site} callee {} requires[{i}]", f.name),
            false,
        )?;
    }
    // Real ownership departure precedes the fresh symbolic post-state.
    // Taken nonreturned identities have no normal caller owner. A borrowed
    // slot is never moved or stored into another owner.
    let returned = match f.result {
        ResultMode::Owner => {
            let r = match f.return_origin {
                Some(ReturnOrigin::TransferParam(param)) => identities
                    .get(param)
                    .copied()
                    .flatten()
                    .filter(|id| taken.contains(id))
                    .ok_or("invalid transfer summary provenance")?,
                Some(ReturnOrigin::Fresh) => {
                    let b = c.arbitrary_buffer(s)?;
                    s.allocate(b)?
                }
                None => return Err("missing resource return provenance".into()),
            };
            // Transfer of an input is not a new identity. Its post-state
            // may differ only subject to the proven invariant/contract.
            if taken.contains(&r) {
                let b = c.arbitrary_buffer(s)?;
                s.heap.insert(r, b);
            }
            Some(r)
        }
        _ => None,
    };
    for id in taken {
        if Some(id) != returned && s.heap.remove(&id).is_none() {
            return Err("missing consumed resource at call completion".into());
        }
    }
    for param in &f.params {
        match param.mode {
            ParamMode::Take => env.current_owner[param.local] = None,
            ParamMode::Share => {}
            ParamMode::Mut => {
                let id = identities[param.local].ok_or("missing exclusive summary origin")?;
                let b = c.arbitrary_buffer(s)?;
                env.current_owner[param.local] = Some(b.clone());
                s.heap.insert(id, b);
            }
            ParamMode::Scalar(_) => {}
        }
    }
    let scalar_result = match f.result {
        ResultMode::Unit => {
            env.result = Some(ResultSnapshot::Unit);
            None
        }
        ResultMode::Scalar(ty) => {
            let v = c.fresh(ty)?;
            env.result = Some(ResultSnapshot::Scalar(v.clone()));
            Some(v)
        }
        ResultMode::Owner => {
            let id = returned.ok_or("resource owner not returned")?;
            env.result = Some(ResultSnapshot::Owner(s.buffer(id)?.clone()));
            None
        }
    };
    for post in &f.ensures {
        c.assume_summary(s, &env, post)?;
    }
    // A caller whose actual preconditions were proved cannot obtain a
    // contradictory ordinary return model by assuming a bogus summary.
    if !c.feasible(s)? {
        return Err(format!("{site}: inconsistent resource call summary"));
    }
    match (dest, f.result) {
        (CallDest::Unit, ResultMode::Unit) => {}
        (CallDest::Scalar(local), ResultMode::Scalar(_)) => s.write_scalar(
            caller,
            *local,
            scalar_result.ok_or("missing scalar result")?,
        )?,
        (CallDest::Owner(local), ResultMode::Owner) => {
            s.install(caller, *local, returned.ok_or("missing owner result")?)?
        }
        _ => return Err("resource call result destination mismatch".into()),
    }
    Ok(())
}

fn execute_op(
    program: &ResourceProgram,
    f: &ResourceFunction,
    c: &mut Context,
    s: &mut State,
    op: &ResourceOp,
    admitted: &BTreeSet<usize>,
    site: &str,
) -> Checked<()> {
    charge(&mut c.work, 1)?;
    use ResourceOp as O;
    match op {
        O::Assign { dest, value } => s.write_scalar(f, *dest, s.scalar(*value)?)?,
        O::Binary {
            dest,
            op,
            left,
            right,
        } => {
            let a = s.scalar(*left)?;
            let b = s.scalar(*right)?;
            let v = math_binary(*op, &a, &b)?;
            if matches!(op, BinOp::Add | BinOp::Sub) {
                c.prove(s, &fit(&v)?, &format!("{site}: checked scalar width"))?;
            }
            let v = c.compact(s, v)?;
            s.write_scalar(f, *dest, v)?;
        }
        O::Not { dest, value } => {
            let v = not(&s.scalar(*value)?)?;
            let v = c.compact(s, v)?;
            s.write_scalar(f, *dest, v)?;
        }
        O::Empty { owner } => {
            let id = s.allocate(Buffer::empty())?;
            s.install(f, *owner, id)?;
        }
        O::Move { source, dest } => {
            let id = s.owned(*source)?;
            s.install(f, *dest, id)?;
            s.slots[*source] = None;
        }
        O::Drop { owner } => {
            let id = s.owned(*owner)?;
            s.slots[*owner] = None;
            s.heap.remove(&id).ok_or("missing dropped resource")?;
        }
        O::Len { owner, dest } => {
            let id = s.resource(f, *owner, false)?;
            s.write_scalar(f, *dest, s.buffer(id)?.len.clone())?;
        }
        O::At { owner, index, dest } => {
            let id = s.resource(f, *owner, false)?;
            let index = s.scalar(*index)?;
            let (v, guard) = s.buffer(id)?.at(&index, &mut c.work)?;
            c.prove(s, &guard, &format!("{site}: initialized resource index"))?;
            let v = c.compact(s, v)?;
            s.write_scalar(f, *dest, v)?;
        }
        O::ReserveTo {
            owner,
            capacity,
            success,
        } => {
            let id = s.resource(f, *owner, true)?;
            let target = s.scalar(*capacity)?;
            target.check(T::U64)?;
            // This is the proof profile, not a new allocator result.
            c.prove(
                s,
                &format!("(<= {} {MAX_CAPACITY})", target.text),
                &format!("{site}: resource reserve proof-domain bound"),
            )?;
            let mut b = s.buffer(id)?.clone();
            let need = math_binary(BinOp::Lt, &b.cap, &target)?;
            let result = c.fresh(T::Bool)?;
            // No-op always true. Legal growth permits both statuses;
            // both keep exact prior prefix and identity.
            s.assumptions
                .push(format!("(or {} {})", need.text, result.text));
            let growth = math_binary(BinOp::And, &need, &result)?;
            b.cap = c.compact(s, ite(&growth, &target, &b.cap)?)?;
            s.heap.insert(id, b);
            c.ensure_buffer(s, id, &format!("{site}: resource reserve invariant"))?;
            s.write_scalar(f, *success, result)?;
        }
        O::Push {
            owner,
            byte,
            success,
        } => {
            let id = s.resource(f, *owner, true)?;
            let byte = s.scalar(*byte)?;
            byte.check(T::U8)?;
            let mut b = s.buffer(id)?.clone();
            let result = math_binary(BinOp::Lt, &b.len, &b.cap)?;
            let result = c.compact(s, result)?;
            let old_len = b.len.clone();
            let increment = math_binary(BinOp::Add, &old_len, &Scalar::u64(1))?;
            b.len = c.compact(s, ite(&result, &increment, &old_len)?)?;
            for (i, cell) in b.bytes.iter_mut().enumerate() {
                charge(&mut c.work, 1)?;
                let at = math_binary(BinOp::Eq, &old_len, &Scalar::u64(i as u64))?;
                let write = math_binary(BinOp::And, &result, &at)?;
                *cell = c.compact(s, ite(&write, &byte, cell)?)?;
            }
            s.heap.insert(id, b);
            c.ensure_buffer(s, id, &format!("{site}: resource push invariant"))?;
            s.write_scalar(f, *success, result)?;
        }
        O::Call { .. } => call(program, f, c, s, op, admitted, site)?,
    }
    Ok(())
}

fn finish(
    f: &ResourceFunction,
    c: &mut Context,
    s: &mut State,
    entry: &Entry,
    exit: &ResourceExit,
    site: &str,
) -> Checked<()> {
    let mut env = entry.env.clone();
    let returned = match (exit, f.result) {
        (ResourceExit::ReturnUnit, ResultMode::Unit) => {
            env.result = Some(ResultSnapshot::Unit);
            None
        }
        (ResourceExit::ReturnScalar(op), ResultMode::Scalar(ty)) => {
            let v = s.scalar(*op)?;
            v.check(ty)?;
            env.result = Some(ResultSnapshot::Scalar(v));
            None
        }
        (ResourceExit::ReturnOwner(local), ResultMode::Owner) => {
            let id = s.owned(*local)?;
            match f.return_origin {
                Some(ReturnOrigin::Fresh) if id >= entry.high_water => {}
                Some(ReturnOrigin::TransferParam(param))
                    if entry.ids.get(param) == Some(&Some(id)) => {}
                _ => return Err(format!("{site}: resource return provenance mismatch")),
            }
            env.result = Some(ResultSnapshot::Owner(s.buffer(id)?.clone()));
            Some((*local, id))
        }
        _ => return Err("resource return mode mismatch".into()),
    };
    let mut live = BTreeSet::new();
    for (local, slot) in s.slots.iter().enumerate() {
        match slot {
            Some(Slot::Owner(id)) if Some((local, *id)) == returned => {
                live.insert(*id);
            }
            Some(Slot::Owner(_)) => return Err(format!("{site}: live unreturned owned resource")),
            Some(Slot::Borrow { identity, .. }) => {
                live.insert(*identity);
            }
            _ => {}
        }
    }
    if live.len() != s.heap.len() || s.heap.keys().any(|id| !live.contains(id)) {
        return Err(format!("{site}: leaked resource identity"));
    }
    for param in &f.params {
        let local = param.local;
        match param.mode {
            ParamMode::Scalar(ty) => {
                let v = s.scalar(Operand::Local(local))?;
                v.check(ty)?;
                env.current_scalar[local] = Some(v);
            }
            ParamMode::Take => env.current_owner[local] = None,
            ParamMode::Share | ParamMode::Mut => {
                let id = entry.ids[local].ok_or("missing resource entry identity")?;
                let exclusive = param.mode == ParamMode::Mut;
                if !matches!(s.slots.get(local).and_then(Option::as_ref),
                    Some(Slot::Borrow{identity,exclusive:mode}) if *identity==id && *mode==exclusive)
                {
                    return Err(format!("{site}: borrowed origin does not survive return"));
                }
                let b = s.buffer(id)?;
                if !exclusive && env.old_owner[local].as_ref() != Some(b) {
                    return Err(format!("{site}: shared resource frame changed"));
                }
                env.current_owner[local] = Some(b.clone());
            }
        }
    }
    for (i, post) in f.ensures.iter().enumerate() {
        c.require_contract(s, &env, post, &format!("{site} ensures[{i}]"), false)?;
    }
    Ok(())
}

fn verify_function(
    program: &ResourceProgram,
    index: usize,
    admitted: &BTreeSet<usize>,
) -> Checked<usize> {
    let f = &program.functions[index];
    let mut c = Context::new();
    let (state, entry) = enter(f, &mut c)?;
    let mut pending = vec![(f.entry, state)];
    let mut visits = 0usize;
    let mut returns = 0usize;
    while let Some((id, mut s)) = pending.pop() {
        visits += 1;
        if visits > MAX_VISITS {
            return Err("resource proof path budget exhausted".into());
        }
        charge(&mut c.work, 1)?;
        let block = f.blocks.get(id).ok_or("invalid resource block")?;
        for (i, op) in block.ops.iter().enumerate() {
            execute_op(
                program,
                f,
                &mut c,
                &mut s,
                op,
                admitted,
                &format!("bb{id}:{i}"),
            )?;
        }
        match &block.exit {
            ResourceExit::Goto(next) => pending.push((*next, s)),
            ResourceExit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let condition = s.scalar(*condition)?;
                condition.check(T::Bool)?;
                let inverse = not(&condition)?;
                let mut other = s.clone();
                other.assumptions.push(inverse.text);
                if c.feasible(&other)? {
                    pending.push((*else_block, other));
                }
                s.assumptions.push(condition.text);
                if c.feasible(&s)? {
                    pending.push((*then_block, s));
                }
            }
            ret => {
                finish(f, &mut c, &mut s, &entry, ret, &format!("bb{id}:return"))?;
                returns += 1;
            }
        }
    }
    if returns == 0 {
        return Err("resource proof has no ordinary return".into());
    }
    Ok(c.queries)
}

/// Check the abstract resource-program structure/peak theorem and prove every
/// actual body bottom-up before its contract can be used. The result is a
/// distinct immutable typed-program token, not admission to any other route.
pub fn verify_resource_program(
    program: &ResourceProgram,
) -> Result<VerifiedResourceProgram, ResourceProofError> {
    let checked = resource_program::check(program).map_err(ResourceProofError::Structural)?;
    let mut admitted = BTreeSet::new();
    let mut queries = 0usize;
    while admitted.len() < program.functions.len() {
        let before = admitted.len();
        for (index, f) in program.functions.iter().enumerate() {
            if admitted.contains(&index) {
                continue;
            }
            if f.blocks
                .iter()
                .flat_map(|b| &b.ops)
                .any(|op| matches!(op,ResourceOp::Call{callee,..} if !admitted.contains(callee)))
            {
                continue;
            }
            let n = verify_function(program, index, &admitted).map_err(|obligation| {
                ResourceProofError::Unknown {
                    function: index,
                    obligation,
                }
            })?;
            queries = queries
                .checked_add(n)
                .ok_or_else(|| ResourceProofError::Unknown {
                    function: index,
                    obligation: "resource query count overflow".into(),
                })?;
            admitted.insert(index);
        }
        if before == admitted.len() {
            return Err(ResourceProofError::Unknown {
                function: program.entry,
                obligation: "resource call graph is not acyclic".into(),
            });
        }
    }
    Ok(VerifiedResourceProgram {
        program: program.clone(),
        bounds: checked.functions,
        proof_queries: queries,
    })
}

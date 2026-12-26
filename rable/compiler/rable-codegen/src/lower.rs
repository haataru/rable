use cranelift_codegen::ir::{
    Block, FuncRef, InstBuilder, MemFlags, StackSlot, StackSlotData, StackSlotKind, TrapCode,
    Value, condcodes::IntCC, types::I64,
};
use cranelift_frontend::{FunctionBuilder, Variable};
use rable_mir::{
    BasicBlock, BinOp, CheckKind, Expr, ExprKind, Function, Place, Statement, Terminator, Ty, UnOp,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type R<T> = Result<T, String>;
const TRAP: TrapCode = TrapCode::unwrap_user(1);
const MAX_FRAME: usize = 256 * 1024;

#[derive(Clone, Copy)]
enum Location {
    Scalar(Variable),
    Array(StackSlot, usize),
    Record(StackSlot, usize),
    Sum(StackSlot, usize),
    BorrowedArray(Variable, usize),
    BorrowedSlice(Variable, Variable),
}

/// Native integer registers always carry 64 bits; booleans are canonical 0/1.
fn scalar(t: &Ty) -> bool {
    super::call_scalar(t) || *t == Ty::Unit
}
fn numeric(t: &Ty) -> bool {
    t.is_integer()
}
fn wide_index(t: &Ty) -> bool {
    matches!(t, Ty::I64 | Ty::U64)
}

#[cfg(test)]
pub(super) fn function(
    b: FunctionBuilder<'_>,
    f: &Function,
    proved: impl Fn(u32) -> bool,
    calls: &BTreeMap<&str, FuncRef>,
) -> R<()> {
    function_with_admission(b, f, proved, |_| false, calls)
}

/// Lower with independent positive check evidence and infeasible-block
/// evidence. The raw test API above cannot manufacture either kind by
/// interpreting absent evidence as a proof.
pub(super) fn function_with_admission(
    mut b: FunctionBuilder<'_>,
    f: &Function,
    proved: impl Fn(u32) -> bool,
    unreachable: impl Fn(usize) -> bool,
    calls: &BTreeMap<&str, FuncRef>,
) -> R<()> {
    if f.blocks.len().saturating_mul(1 + f.locals.len()) > 4_000_000 {
        return Err("native CFG exceeds backend resource limit".into());
    }
    let inputs = initialized_inputs(f)?;
    let blocks: Vec<_> = f.blocks.iter().map(|_| b.create_block()).collect();
    let mut locs = Vec::new();
    let mut frame = 0usize;
    for (i, l) in f.locals.iter().enumerate() {
        let loc = match &l.ty {
            t if scalar(t) => {
                if matches!(t, Ty::Enum { .. }) {
                    super::enum_variants(t)?;
                }
                let v = Variable::from_u32(u32::try_from(i).map_err(|_| "too many locals")?);
                b.declare_var(v, I64);
                Location::Scalar(v)
            }
            t if t.borrowed_slice().is_some() && f.params.contains(&i) && !l.mutable => {
                let ptr = Variable::from_u32(u32::try_from(i).map_err(|_| "too many locals")?);
                let len_id = f.locals.len().checked_add(i).ok_or("too many locals")?;
                let len = Variable::from_u32(u32::try_from(len_id).map_err(|_| "too many locals")?);
                b.declare_var(ptr, I64);
                b.declare_var(len, I64);
                Location::BorrowedSlice(ptr, len)
            }
            t if t.borrowed_array().is_some() && f.params.contains(&i) && !l.mutable => {
                let (_, len, _) = t
                    .borrowed_array()
                    .ok_or("invalid native borrowed array shape")?;
                let v = Variable::from_u32(u32::try_from(i).map_err(|_| "too many native locals")?);
                b.declare_var(v, I64);
                Location::BorrowedArray(v, len)
            }
            t @ Ty::Array(..) => {
                let n = super::owned_array_words(t)?;
                let size = n.checked_mul(8).ok_or("native array too large")?.max(8);
                frame = frame
                    .checked_add(size)
                    .filter(|n| *n <= MAX_FRAME)
                    .ok_or("native arrays exceed frame budget (256 KiB)")?;
                Location::Array(
                    b.create_sized_stack_slot(StackSlotData::new(
                        StackSlotKind::ExplicitSlot,
                        size as u32,
                        3,
                    )),
                    n,
                )
            }
            Ty::Record { .. } => {
                let n = super::record_words(&l.ty)?;
                let size = n * 8;
                frame = frame
                    .checked_add(size)
                    .filter(|n| *n <= MAX_FRAME)
                    .ok_or("native aggregates exceed frame budget (256 KiB)")?;
                Location::Record(
                    b.create_sized_stack_slot(StackSlotData::new(
                        StackSlotKind::ExplicitSlot,
                        size as u32,
                        3,
                    )),
                    n,
                )
            }
            Ty::Sum { .. } => {
                let n = super::sum_words(&l.ty)?;
                let size = n * 8;
                frame = frame
                    .checked_add(size)
                    .filter(|n| *n <= MAX_FRAME)
                    .ok_or("native sum exceeds frame budget (256 KiB)")?;
                Location::Sum(
                    b.create_sized_stack_slot(StackSlotData::new(
                        StackSlotKind::ExplicitSlot,
                        size as u32,
                        3,
                    )),
                    n,
                )
            }
            _ => return Err(format!("unsupported native local type: {:?}", l.ty)),
        };
        locs.push(loc);
    }
    // Identity of a proof is global to the function, even if a duplicate
    // occurs in a dead branch. Reject before pruning any literal branch.
    let mut ids = BTreeSet::new();
    for block in &f.blocks {
        for stmt in &block.statements {
            if let Statement::Check { id, .. } = stmt
                && !ids.insert(*id)
            {
                return Err(format!("{}: duplicate proof identity #{id}", f.name));
            }
        }
    }
    // Fresh function-entry block: the source CFG's entry can be a loop target.
    let start = b.create_block();
    b.append_block_params_for_function_params(start);
    b.switch_to_block(start);
    let params = b.block_params(start).to_vec();
    if params.len() != super::signature_words(f)? {
        return Err("native parameter arity mismatch".into());
    }
    let mut words = params.into_iter();
    let return_ptr = if super::aggregate_result_words(&f.ret)?.is_some() {
        Some(
            words
                .next()
                .ok_or("missing native aggregate result pointer")?,
        )
    } else {
        None
    };
    for n in &f.params {
        match locs.get(*n) {
            Some(Location::Scalar(var) | Location::BorrowedArray(var, _)) => {
                b.def_var(*var, words.next().ok_or("missing native scalar parameter")?);
            }
            Some(Location::BorrowedSlice(ptr, len)) => {
                b.def_var(*ptr, words.next().ok_or("missing native slice pointer")?);
                b.def_var(*len, words.next().ok_or("missing native slice length")?);
            }
            Some(
                Location::Array(slot, len) | Location::Record(slot, len) | Location::Sum(slot, len),
            ) => {
                // All slots are freshly allocated in this callee. Even a
                // zero-length array is initialized as a value, with no words.
                for i in 0..*len {
                    let v = words.next().ok_or("missing native aggregate element")?;
                    b.ins().stack_store(v, *slot, (8 * i) as i32);
                }
            }
            None => return Err("invalid parameter location".into()),
        }
    }
    if words.next().is_some() {
        return Err("excess native parameter words".into());
    }
    b.ins().jump(blocks[f.entry], &[]);

    let mut s = State {
        b,
        f,
        blocks,
        locs,
        frame,
        return_ptr,
        initialized: vec![],
        facts: vec![],
    };
    for (i, block) in f.blocks.iter().enumerate() {
        let Some(input) = &inputs[i] else { continue };
        s.b.switch_to_block(s.blocks[i]);
        s.initialized.clone_from(input);
        s.facts.clear();
        let dead = unreachable(i);
        if dead {
            // Explicit whole-program evidence that this block was infeasible.
            // Keep the structural CFG for strict lowering, but never execute
            // even its first effect if the verified path claim is mistaken.
            // A false guard is not a proof of any individual check predicate.
            let impossible = s.b.ins().iconst(I64, 0);
            s.b.ins().trapz(impossible, TRAP);
        }
        for stmt in &block.statements {
            match stmt {
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    if predicate.ty != Ty::Bool {
                        return Err(format!("{}: invalid predicate for check #{id}", f.name));
                    }
                    if !dead {
                        if !proved(*id) {
                            return Err(format!(
                                "{}: missing or invalid proof for check #{id}",
                                f.name
                            ));
                        }
                        s.facts.push((*kind, predicate));
                    }
                    // A certified dead block emits no proof facts; the
                    // mandatory trap dominates its whole body.
                }
                Statement::Call {
                    dest,
                    function,
                    args,
                } => {
                    super::shared_ref::validate_aliases(s.f, args)?;
                    let target = *calls
                        .get(function.as_str())
                        .ok_or("unresolved native call")?;
                    let aggregate_size = super::aggregate_result_words(s.ty(*dest)?)?;
                    let mut values = Vec::new();
                    for e in args {
                        let count = super::argument_words(&e.ty)?;
                        match &e.ty {
                            Ty::Array(..) | Ty::Record { .. } | Ty::Sum { .. } => {
                                let cells = s.aggregate(e)?;
                                if cells.len() != count {
                                    return Err("native aggregate argument shape mismatch".into());
                                }
                                values.extend(cells);
                            }
                            t if t.borrowed_slice().is_some() => {
                                let (ptr, len) = s.slice_arg(e)?;
                                values.extend([ptr, len]);
                            }
                            Ty::Ref { .. } => values.push(s.reference_arg(e)?),
                            _ => values.push(s.value(e)?),
                        }
                        if values.len() > super::MAX_ABI_WORDS {
                            return Err("native call exceeds 32 flattened ABI words".into());
                        }
                    }
                    if let Some(len) = aggregate_size {
                        if values.len() >= super::MAX_ABI_WORDS {
                            return Err("native aggregate call exceeds 32 ABI words including result pointer".into());
                        }
                        let (dest_slot, dest_len) = match s.loc(*dest)? {
                            Location::Array(slot, len)
                            | Location::Record(slot, len)
                            | Location::Sum(slot, len) => (slot, len),
                            _ => {
                                return Err(
                                    "native result destination is not aggregate storage".into()
                                );
                            }
                        };
                        if dest_len != len {
                            return Err("native aggregate destination shape mismatch".into());
                        }
                        // A separate statically allocated scratch slot per
                        // call site keeps the hidden pointer distinct from
                        // every source-level local, including destination
                        // and arguments. These words are read only after the
                        // callee completes every result store and returns.
                        let scratch = s.result_slot(len)?;
                        let ptr = s.b.ins().stack_addr(I64, scratch, 0);
                        values.insert(0, ptr);
                        s.b.ins().call(target, &values);
                        for i in 0..len {
                            let cell = s.b.ins().stack_load(I64, scratch, (8 * i) as i32);
                            s.b.ins().stack_store(cell, dest_slot, (8 * i) as i32);
                        }
                    } else {
                        let inst = s.b.ins().call(target, &values);
                        let value =
                            *s.b.inst_results(inst)
                                .first()
                                .ok_or("native call missing scalar return")?;
                        let Location::Scalar(var) = s.loc(*dest)? else {
                            return Err("native call destination is not scalar".into());
                        };
                        s.b.def_var(var, value);
                    }
                    s.initialized[*dest] = true;
                    s.facts.clear();
                }
                Statement::Assign { place, value } => {
                    s.assign(place, value)?;
                    // Facts apply to the value of locals at their check point,
                    // not to subsequent values after writes.
                    s.facts.clear();
                }
            }
        }
        match &block.terminator {
            Terminator::Goto(n) => {
                s.b.ins().jump(s.blocks[*n], &[]);
            }
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                if condition.ty != Ty::Bool {
                    return Err("non-boolean branch".into());
                }
                if let Some(target) = literal_branch(condition, *then_block, *else_block) {
                    s.b.ins().jump(s.blocks[target], &[]);
                } else {
                    let v = s.value(condition)?;
                    s.b.ins()
                        .brif(v, s.blocks[*then_block], &[], s.blocks[*else_block], &[]);
                }
            }
            Terminator::Return(e) => {
                if e.ty != f.ret {
                    return Err("native return type mismatch".into());
                }
                if let Some(ptr) = s.return_ptr {
                    let cells = s.aggregate(e)?;
                    let len = super::aggregate_result_words(&f.ret)?
                        .ok_or("native aggregate return shape")?;
                    if cells.len() != len {
                        return Err("native aggregate return length mismatch".into());
                    }
                    // Evaluate the complete value before touching the hidden
                    // caller slot. This pointer never enters a source local.
                    for (i, v) in cells.into_iter().enumerate() {
                        s.b.ins().store(MemFlags::new(), v, ptr, (8 * i) as i32);
                    }
                    let sentinel = s.b.ins().iconst(I64, 0);
                    s.b.ins().return_(&[sentinel]);
                } else {
                    let value = s.value(e)?;
                    s.b.ins().return_(&[value]);
                }
            }
            Terminator::Unreachable => {
                s.b.ins().trap(TRAP);
            }
        }
    }
    s.b.seal_all_blocks();
    s.b.finalize();
    Ok(())
}

// Do not infer proof reachability from arbitrary expressions. A typed
// boolean literal has no evaluation effects and always selects one edge.
// Use this single decision both for dataflow and actual machine CFG.
fn literal_branch(condition: &Expr, then_block: usize, else_block: usize) -> Option<usize> {
    match (&condition.ty, &condition.kind) {
        (Ty::Bool, ExprKind::Bool(true)) => Some(then_block),
        (Ty::Bool, ExprKind::Bool(false)) => Some(else_block),
        _ => None,
    }
}

fn successors(bb: &BasicBlock) -> impl Iterator<Item = usize> {
    let a = match &bb.terminator {
        Terminator::Goto(n) => [Some(*n), None],
        Terminator::Branch {
            condition,
            then_block,
            else_block,
        } => match literal_branch(condition, *then_block, *else_block) {
            Some(target) => [Some(target), None],
            None => [Some(*then_block), Some(*else_block)],
        },
        _ => [None, None],
    };
    a.into_iter().flatten()
}

/// Forward must analysis; NULL entry means unreachable, not an all-initialized
/// predecessor. Never trust Cranelift's default values or uninitialized slots.
fn initialized_inputs(f: &Function) -> R<Vec<Option<Vec<bool>>>> {
    if f.entry >= f.blocks.len() {
        return Err("invalid native entry block".into());
    }
    let mut input = vec![None; f.blocks.len()];
    let mut initial = vec![false; f.locals.len()];
    for n in &f.params {
        *initial.get_mut(*n).ok_or("invalid parameter local")? = true;
    }
    input[f.entry] = Some(initial);
    let mut work = VecDeque::from([f.entry]);
    while let Some(i) = work.pop_front() {
        let mut out = input[i].clone().ok_or("unreachable predecessor")?;
        for s in &f.blocks[i].statements {
            match s {
                Statement::Assign {
                    place: Place::Local(n),
                    ..
                }
                | Statement::Call { dest: n, .. } => {
                    *out.get_mut(*n).ok_or("invalid assignment local")? = true;
                }
                _ => {}
            }
        }
        for j in successors(&f.blocks[i]) {
            let slot = input.get_mut(j).ok_or("invalid CFG target")?;
            let changed = match slot {
                None => {
                    *slot = Some(out.clone());
                    true
                }
                Some(old) => {
                    let mut changed = false;
                    for (o, v) in old.iter_mut().zip(&out) {
                        if *o && !*v {
                            *o = false;
                            changed = true;
                        }
                    }
                    changed
                }
            };
            if changed {
                work.push_back(j);
            }
        }
    }
    Ok(input)
}

struct State<'b, 'p> {
    b: FunctionBuilder<'b>,
    f: &'p Function,
    blocks: Vec<Block>,
    locs: Vec<Location>,
    frame: usize,
    return_ptr: Option<Value>,
    initialized: Vec<bool>,
    facts: Vec<(CheckKind, &'p Expr)>,
}

impl State<'_, '_> {
    fn result_slot(&mut self, len: usize) -> R<StackSlot> {
        let size = len
            .checked_mul(8)
            .ok_or("native aggregate result size overflow")?
            .max(8);
        self.frame = self
            .frame
            .checked_add(size)
            .filter(|n| *n <= MAX_FRAME)
            .ok_or("native aggregate result exceeds frame budget (256 KiB)")?;
        Ok(self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size as u32,
            3,
        )))
    }

    fn loc(&self, n: usize) -> R<Location> {
        self.locs
            .get(n)
            .copied()
            .ok_or_else(|| "invalid local".into())
    }
    fn ty(&self, n: usize) -> R<&Ty> {
        self.f
            .locals
            .get(n)
            .map(|l| &l.ty)
            .ok_or_else(|| "invalid local".into())
    }
    fn read(&self, n: usize) -> R<()> {
        if self.initialized.get(n) == Some(&true) {
            Ok(())
        } else {
            Err("read before definite initialization".into())
        }
    }
    fn assign(&mut self, place: &Place, value: &Expr) -> R<()> {
        match place {
            Place::Local(n) => {
                if self.ty(*n)? != &value.ty {
                    return Err("assignment type mismatch".into());
                }
                match self.loc(*n)? {
                    Location::BorrowedArray(..) | Location::BorrowedSlice(..) => {
                        return Err("native reference local cannot be assigned".into());
                    }
                    Location::Scalar(var) => {
                        let v = self.value(value)?;
                        self.b.def_var(var, v);
                    }
                    Location::Array(slot, _)
                    | Location::Record(slot, _)
                    | Location::Sum(slot, _) => {
                        let items = self.aggregate(value)?;
                        for (i, v) in items.into_iter().enumerate() {
                            self.b.ins().stack_store(v, slot, (i * 8) as i32);
                        }
                    }
                }
                self.initialized[*n] = true;
            }
            Place::Field { local, path } => {
                let (offset, width) = super::record_field_place(self.f, *local, path, &value.ty)?;
                self.read(*local)?;
                let Location::Record(slot, root_words) = self.loc(*local)? else {
                    return Err("native record place owner has no owned record slot".into());
                };
                if root_words != super::record_words(self.ty(*local)?)?
                    || offset.checked_add(width).is_none_or(|end| end > root_words)
                {
                    return Err("native record place storage width mismatch".into());
                }
                // Snapshot *all* source words first. The RHS may be another
                // subtree of the same owner, so interleaving stores and reads
                // would break deep by-value assignment semantics.
                let cells = if super::field_scalar(&value.ty) {
                    vec![self.value(value)?]
                } else {
                    self.aggregate(value)?
                };
                if cells.len() != width {
                    return Err("native record field assignment value width mismatch".into());
                }
                for (i, v) in cells.into_iter().enumerate() {
                    self.b.ins().stack_store(v, slot, ((offset + i) * 8) as i32);
                }
                // Owner was already initialized. No other word is written.
                // The caller clears the entire proof-fact set after assignment.
            }
            Place::FieldIndex { local, path, index } => {
                let (offset, len) =
                    super::record_field_index_place(self.f, *local, path, index, &value.ty)?;
                self.read(*local)?;
                let Location::Record(slot, root_words) = self.loc(*local)? else {
                    return Err("native indexed record place owner has no owned record slot".into());
                };
                let array_ty = self
                    .ty(*local)?
                    .record_field_path(path)
                    .ok_or("native indexed array field missing")?
                    .1
                    .clone();
                let width = super::owned_array_words(&array_ty)?;
                if root_words != super::record_words(self.ty(*local)?)?
                    || offset.checked_add(width).is_none_or(|end| end > root_words)
                {
                    return Err("native indexed record place storage width mismatch".into());
                }
                // The MIR source lowering snapshots effectful RHS before
                // evaluating the index; evaluate the exact scalar before
                // any store even for directly supplied typed MIR.
                if super::record_array(&array_ty) {
                    let layout = array_ty
                        .owned_record_array_layout()
                        .ok_or("native record array field layout")?;
                    let cells = self.aggregate(value)?;
                    if cells.len() != layout.element_words {
                        return Err("native record-array field element width mismatch".into());
                    }
                    if let Some(addr) = self.record_cell_address(slot, offset, &layout, index)? {
                        for (i, v) in cells.into_iter().enumerate() {
                            self.b.ins().store(MemFlags::new(), v, addr, (8 * i) as i32);
                        }
                    }
                } else {
                    let v = self.value(value)?;
                    let addr = self.record_array_address(slot, offset, len, index)?;
                    self.b.ins().store(MemFlags::new(), v, addr, 0);
                }
            }
            Place::DerefIndex { local, index } => {
                let reference = Expr {
                    ty: self.ty(*local)?.clone(),
                    kind: ExprKind::Local(*local),
                };
                if let Some((element, len, exclusive)) = reference.ty.borrowed_array() {
                    if !exclusive || &value.ty != element {
                        return Err(
                            "native reference store requires exact exclusive array parameter"
                                .into(),
                        );
                    }
                    let base = self.reference_param(&reference, *local, len)?;
                    let v = self.value(value)?;
                    let p = self.index_address(base, len, index)?;
                    self.b.ins().store(MemFlags::new(), v, p, 0);
                } else if let Some((element, exclusive)) = reference.ty.borrowed_slice() {
                    if !exclusive || &value.ty != element || index.ty != Ty::U64 {
                        return Err("native slice store requires exact exclusive slice parameter and u64 index".into());
                    }
                    let base = Expr {
                        ty: Ty::Slice(Box::new(element.clone())),
                        kind: ExprKind::Deref(Box::new(reference)),
                    };
                    let v = self.value(value)?;
                    let p = self.slice_index_address(&base, index)?;
                    self.b.ins().store(MemFlags::new(), v, p, 0);
                } else {
                    return Err(
                        "native reference store must target array or slice reference".into(),
                    );
                }
            }
            Place::Index { local, index } => {
                self.read(*local)?;
                if !matches!(self.ty(*local)?,Ty::Array(elem,_) if elem.as_ref()==&value.ty) {
                    return Err("indexed assignment type mismatch".into());
                }
                if let Some(layout) = self.ty(*local)?.owned_record_array_layout() {
                    if !self.f.locals[*local].mutable || self.f.params.contains(local) {
                        return Err("native record-array write requires mutable owned local".into());
                    }
                    let Location::Array(slot, width) = self.loc(*local)? else {
                        return Err("native record-array storage missing".into());
                    };
                    if width != layout.words {
                        return Err("native record-array storage width mismatch".into());
                    }
                    let cells = self.aggregate(value)?;
                    if cells.len() != layout.element_words {
                        return Err("native record-array element width mismatch".into());
                    }
                    if let Some(addr) = self.record_cell_address(slot, 0, &layout, index)? {
                        for (i, v) in cells.into_iter().enumerate() {
                            self.b.ins().store(MemFlags::new(), v, addr, (8 * i) as i32);
                        }
                    }
                } else {
                    let v = self.value(value)?;
                    let p = self.address(*local, index)?;
                    self.b.ins().store(MemFlags::new(), v, p, 0);
                }
            }
        }
        Ok(())
    }

    /// The compiler's bounds predicate must refer to this expression and
    /// exactly this length at this point. A certificate somewhere else in
    /// the function is not authority to eliminate this particular guard.
    fn address(&mut self, n: usize, i: &Expr) -> R<Value> {
        let Location::Array(slot, len) = self.loc(n)? else {
            return Err("indexing non-array".into());
        };
        if !matches!(self.ty(n)?, Ty::Array(elem,length) if super::field_scalar(elem) && *length == len)
        {
            return Err("native scalar index requires scalar array storage".into());
        }
        let base = self.b.ins().stack_addr(I64, slot, 0);
        self.index_address(base, len, i)
    }

    /// Relative bounds are checked before multiplication/address formation.
    /// Unlike scalar cells, a record access spans an entire exact stride.
    /// Keep a runtime guard independently of check erasure in this phase.
    /// Empty arrays never form even a dead one-past pointer.
    fn record_cell_address(
        &mut self,
        slot: StackSlot,
        offset: usize,
        layout: &rable_mir::RecordArrayLayout,
        i: &Expr,
    ) -> R<Option<Value>> {
        if !wide_index(&i.ty) {
            return Err("native record-array index must be i64 or u64".into());
        }
        let index = self.value(i)?;
        let ok = self
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThan, index, layout.length as i64);
        self.b.ins().trapz(ok, TRAP);
        if layout.length == 0 {
            return Ok(None);
        }
        let byte_offset = i32::try_from(
            offset
                .checked_mul(8)
                .ok_or("native record-array offset overflow")?,
        )
        .map_err(|_| "native record-array offset overflow")?;
        let stride = layout
            .element_words
            .checked_mul(8)
            .ok_or("native record-array stride overflow")?;
        let base = self.b.ins().stack_addr(I64, slot, byte_offset);
        let bytes = self.b.ins().imul_imm(index, stride as i64);
        Ok(Some(self.b.ins().iadd(base, bytes)))
    }

    fn record_cell(&mut self, base: &Expr, i: &Expr, element: &Ty) -> R<Vec<Value>> {
        let layout = base
            .ty
            .owned_record_array_layout()
            .ok_or("native record-array index layout")?;
        if !matches!(&base.ty, Ty::Array(t, _) if t.as_ref() == element) || !wide_index(&i.ty) {
            return Err("native record-array index type mismatch".into());
        }
        let storage = if let ExprKind::Local(id) = base.kind {
            if self.ty(id)? != &base.ty {
                return Err("native record-array local mismatch".into());
            }
            self.read(id)?;
            let Location::Array(slot, width) = self.loc(id)? else {
                return Err("native record-array storage missing".into());
            };
            Some((slot, 0, width))
        } else {
            self.record_storage(base)?
        };
        if let Some((slot, offset, width)) = storage {
            if width != layout.words {
                return Err("native record-array projection width mismatch".into());
            }
            if let Some(addr) = self.record_cell_address(slot, offset, &layout, i)? {
                return Ok((0..layout.element_words)
                    .map(|w| {
                        self.b
                            .ins()
                            .load(I64, MemFlags::new(), addr, (8 * w) as i32)
                    })
                    .collect());
            }
            return Ok((0..layout.element_words)
                .map(|_| self.b.ins().iconst(I64, 0))
                .collect());
        }
        // For a non-storage array expression, snapshot every owned element
        // before selecting by relative index in registers, not pointers.
        let cells = self.aggregate(base)?;
        if cells.len() != layout.words {
            return Err("native record-array value width mismatch".into());
        }
        let index = self.value(i)?;
        let ok = self
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThan, index, layout.length as i64);
        self.b.ins().trapz(ok, TRAP);
        let mut selected: Vec<_> = (0..layout.element_words)
            .map(|_| self.b.ins().iconst(I64, 0))
            .collect();
        for (j, chunk) in cells.chunks_exact(layout.element_words).enumerate() {
            let eq = self.b.ins().icmp_imm(IntCC::Equal, index, j as i64);
            for (dest, word) in selected.iter_mut().zip(chunk) {
                *dest = self.b.ins().select(eq, *word, *dest);
            }
        }
        Ok(selected)
    }

    fn record_array_address(
        &mut self,
        slot: StackSlot,
        offset: usize,
        len: usize,
        i: &Expr,
    ) -> R<Value> {
        // With a zero-width terminal field there is no storage cell at its
        // offset, which may be one-past the record. Use an in-slot base for
        // the dead access after the mandatory zero-length trap instead.
        let byte_offset = if len == 0 {
            0
        } else {
            i32::try_from(
                offset
                    .checked_mul(8)
                    .ok_or("native array-field offset overflow")?,
            )
            .map_err(|_| "native array-field offset overflow")?
        };
        let base = self.b.ins().stack_addr(I64, slot, byte_offset);
        self.index_address(base, len, i)
    }

    fn index_address(&mut self, base: Value, len: usize, i: &Expr) -> R<Value> {
        if !wide_index(&i.ty) {
            return Err("native index must be i64 or u64".into());
        }
        let admitted = self
            .facts
            .iter()
            .any(|(k, p)| *k == CheckKind::Bounds && bounds(p, i, len));
        let index = self.value(i)?;
        if len == 0 || !admitted {
            // One unsigned comparison excludes signed negative values as well.
            // A zero-length array never has a valid cell to access.
            let ok = self
                .b
                .ins()
                .icmp_imm(IntCC::UnsignedLessThan, index, len as i64);
            self.b.ins().trapz(ok, TRAP);
        }
        let bytes = self.b.ins().ishl_imm(index, 3);
        Ok(self.b.ins().iadd(base, bytes))
    }

    /// The pointer value is consumed only by private ABI calls, not by
    /// value(), scalar arithmetic, assignments, or external result returns.
    fn reference_arg(&mut self, e: &Expr) -> R<Value> {
        let (element, len, exclusive) =
            e.ty.borrowed_array()
                .ok_or("unsupported native reference argument")?;
        match &e.kind {
            ExprKind::Borrow { mutable, local } if *mutable == exclusive => {
                if !matches!(self.ty(*local)?,Ty::Array(t,n) if t.as_ref()==element && *n==len)
                    || (exclusive && !self.f.locals[*local].mutable)
                {
                    return Err("native reference borrow must name an exact owned array".into());
                }
                self.read(*local)?;
                let Location::Array(slot, n) = self.loc(*local)? else {
                    return Err("native borrow owner is not owned array storage".into());
                };
                if n != len {
                    return Err("native borrow shape mismatch".into());
                }
                Ok(self.b.ins().stack_addr(I64, slot, 0))
            }
            ExprKind::Local(n) => self.reference_param(e, *n, len),
            _ => Err("native reference argument is not an exact borrow or parameter".into()),
        }
    }

    fn reference_param(&mut self, e: &Expr, local: usize, len: usize) -> R<Value> {
        if !self.f.params.contains(&local)
            || self.ty(local)? != &e.ty
            || self.f.locals[local].mutable
        {
            return Err("native reference operand is not an exact reference parameter".into());
        }
        self.read(local)?;
        let Location::BorrowedArray(pointer, n) = self.loc(local)? else {
            return Err("native reference parameter storage missing".into());
        };
        if n != len {
            return Err("native reference parameter length mismatch".into());
        }
        Ok(self.b.use_var(pointer))
    }

    fn deref_array(&mut self, e: &Expr) -> R<(Value, usize)> {
        let ExprKind::Deref(reference) = &e.kind else {
            return Err("native dereference expected".into());
        };
        let (element, len, _) = reference
            .ty
            .borrowed_array()
            .ok_or("native dereference must use array reference")?;
        if !matches!(&e.ty,Ty::Array(t,n) if t.as_ref()==element && *n==len) {
            return Err("native dereference array shape mismatch".into());
        }
        let ExprKind::Local(n) = reference.kind else {
            return Err("native dereference requires an exact parameter".into());
        };
        Ok((self.reference_param(reference, n, len)?, len))
    }

    fn slice_arg(&mut self, e: &Expr) -> R<(Value, Value)> {
        let (element, exclusive) =
            e.ty.borrowed_slice()
                .ok_or("unsupported native slice argument")?;
        match &e.kind {
            ExprKind::BorrowSlice { local, start, len } => {
                let Ty::Array(elem, n) = self.ty(*local)? else {
                    return Err("native slice owner not array".into());
                };
                let n = *n;
                if elem.as_ref() != element
                    || n > 256
                    || start.ty != Ty::U64
                    || len.ty != Ty::U64
                    || (exclusive && !self.f.locals[*local].mutable)
                {
                    return Err("native slice requires exact bounded array and u64 extent".into());
                }
                self.read(*local)?;
                let Location::Array(slot, actual) = self.loc(*local)? else {
                    return Err("missing native slice owner storage".into());
                };
                if actual != n {
                    return Err("native slice storage length mismatch".into());
                }
                let start = self.value(start)?;
                let len = self.value(len)?;
                // Independently validate the extent before computing a pointer.
                // Compare without adding start+len: oversized inputs cannot wrap
                // to a valid extent. A one-past pointer is allowed for len=0.
                let start_ok =
                    self.b
                        .ins()
                        .icmp_imm(IntCC::UnsignedLessThanOrEqual, start, n as i64);
                self.b.ins().trapz(start_ok, TRAP);
                let end = self.b.ins().iconst(I64, n as i64);
                let remaining = self.b.ins().isub(end, start);
                let extent_ok = self
                    .b
                    .ins()
                    .icmp(IntCC::UnsignedLessThanOrEqual, len, remaining);
                self.b.ins().trapz(extent_ok, TRAP);
                let cap_ok = self.b.ins().icmp_imm(
                    IntCC::UnsignedLessThanOrEqual,
                    len,
                    rable_mir::MAX_SHARED_SLICE_LEN as i64,
                );
                self.b.ins().trapz(cap_ok, TRAP);
                let offset = self.b.ins().ishl_imm(start, 3);
                let base = self.b.ins().stack_addr(I64, slot, 0);
                let ptr = self.b.ins().iadd(base, offset);
                Ok((ptr, len))
            }
            ExprKind::BorrowSharedSubslice { parent, start, len }
            | ExprKind::BorrowExclusiveSubslice { parent, start, len } => {
                super::shared_ref::validate_subslice(
                    self.f,
                    &e.ty,
                    *parent,
                    start,
                    len,
                    matches!(e.kind, ExprKind::BorrowExclusiveSubslice { .. }),
                )?;
                let (base, parent_len) = self.slice_param(e, *parent)?;
                let start = self.value(start)?;
                let len = self.value(len)?;
                // Independently check the active parent's logical extent.
                // Compare without start+len: oversized inputs cannot wrap
                // into a valid child. No pointer offset is formed until
                // the parent cap, start and remaining extent all hold.
                let cap_ok = self.b.ins().icmp_imm(
                    IntCC::UnsignedLessThanOrEqual,
                    parent_len,
                    rable_mir::MAX_SHARED_SLICE_LEN as i64,
                );
                self.b.ins().trapz(cap_ok, TRAP);
                let start_ok = self
                    .b
                    .ins()
                    .icmp(IntCC::UnsignedLessThanOrEqual, start, parent_len);
                self.b.ins().trapz(start_ok, TRAP);
                let remaining = self.b.ins().isub(parent_len, start);
                let len_ok = self
                    .b
                    .ins()
                    .icmp(IntCC::UnsignedLessThanOrEqual, len, remaining);
                self.b.ins().trapz(len_ok, TRAP);
                // The parent is a private stack-backed slice parameter,
                // and start <= parent_len <= the checked slice cap. An
                // end-empty child may point one past, but this operation
                // neither loads nor stores any cell.
                let offset = self.b.ins().ishl_imm(start, 3);
                let ptr = self.b.ins().iadd(base, offset);
                Ok((ptr, len))
            }
            ExprKind::Local(n) => self.slice_param(e, *n),
            _ => Err("native slice argument must be borrow or exact forwarded parameter".into()),
        }
    }

    fn slice_param(&mut self, e: &Expr, n: usize) -> R<(Value, Value)> {
        if e.ty.borrowed_slice().is_none()
            || !self.f.params.contains(&n)
            || self.ty(n)? != &e.ty
            || self.f.locals[n].mutable
        {
            return Err("native slice operand is not an exact reference parameter".into());
        }
        self.read(n)?;
        let Location::BorrowedSlice(ptr, len) = self.loc(n)? else {
            return Err("missing native slice parameter storage".into());
        };
        Ok((self.b.use_var(ptr), self.b.use_var(len)))
    }

    fn deref_slice(&mut self, e: &Expr) -> R<(Value, Value)> {
        let ExprKind::Deref(reference) = &e.kind else {
            return Err("native slice dereference expected".into());
        };
        if !matches!(&e.ty, Ty::Slice(elem) if reference.ty.borrowed_slice().is_some_and(|(e,_)|e==elem.as_ref()))
        {
            return Err("native slice dereference type mismatch".into());
        }
        let ExprKind::Local(n) = reference.kind else {
            return Err("native slice requires runtime parameter".into());
        };
        self.slice_param(reference, n)
    }

    /// Compute the same relative guard for reads and exclusive writes. Only
    /// the exact same slice expression/length and index admits elision.
    fn slice_index_address(&mut self, base: &Expr, i: &Expr) -> R<Value> {
        if i.ty != Ty::U64 {
            return Err("native slice index must be u64".into());
        }
        let admitted = self
            .facts
            .iter()
            .any(|(k, p)| *k == CheckKind::Bounds && slice_bounds(p, base, i));
        let (ptr, len) = self.deref_slice(base)?;
        let index = self.value(i)?;
        if !admitted {
            let ok = self.b.ins().icmp(IntCC::UnsignedLessThan, index, len);
            self.b.ins().trapz(ok, TRAP);
        }
        let offset = self.b.ins().ishl_imm(index, 3);
        Ok(self.b.ins().iadd(ptr, offset))
    }

    /// Follow a typed declaration-index projection chain directly into the
    /// owner's flattened stack slot. The validated record depth bounds this
    /// traversal. Return None for a by-value literal rather than a local.
    fn record_storage(&self, e: &Expr) -> R<Option<(StackSlot, usize, usize)>> {
        match &e.kind {
            ExprKind::Local(n) if matches!(e.ty, Ty::Record { .. }) => {
                if self.ty(*n)? != &e.ty {
                    return Err("native record local nominal mismatch".into());
                }
                self.read(*n)?;
                let Location::Record(slot, words) = self.loc(*n)? else {
                    return Err("native record storage missing".into());
                };
                if words != super::record_words(&e.ty)? {
                    return Err("native record storage width mismatch".into());
                }
                Ok(Some((slot, 0, words)))
            }
            ExprKind::Field(base, index) => {
                let (offset, words, ty) = super::record_field(&base.ty, *index)?;
                if ty != &e.ty {
                    return Err("native record field nominal/type mismatch".into());
                }
                if let Some((slot, parent_start, parent_words)) = self.record_storage(base)? {
                    if offset
                        .checked_add(words)
                        .is_none_or(|end| end > parent_words)
                    {
                        return Err("native record field exceeds parent storage".into());
                    }
                    let start = parent_start
                        .checked_add(offset)
                        .ok_or("native record field offset overflow")?;
                    Ok(Some((slot, start, words)))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }

    fn record_projection(&mut self, e: &Expr) -> R<Vec<Value>> {
        let ExprKind::Field(base, index) = &e.kind else {
            return Err("native record projection expected".into());
        };
        let (offset, words, ty) = super::record_field(&base.ty, *index)?;
        if ty != &e.ty {
            return Err("native record field nominal/type mismatch".into());
        }
        if let Some((slot, start, width)) = self.record_storage(e)? {
            if width != words {
                return Err("native record projection storage mismatch".into());
            }
            // Load only the requested subtree, including a one-word leaf.
            Ok((start..start + width)
                .map(|i| self.b.ins().stack_load(I64, slot, (8 * i) as i32))
                .collect())
        } else {
            // A literal is evaluated as a deep by-value snapshot before
            // selecting its child. No source-visible pointer or alias.
            let cells = self.aggregate(base)?;
            if cells.len() != super::record_words(&base.ty)? {
                return Err("native record projection base width mismatch".into());
            }
            cells
                .get(offset..offset + words)
                .map(|slice| slice.to_vec())
                .ok_or("native record projection outside value".into())
        }
    }

    /// Read tag before any selected payload load, including an empty field.
    fn sum_projection(
        &mut self,
        base: &Expr,
        variant: usize,
        field: usize,
        result: &Ty,
    ) -> R<Vec<Value>> {
        let (offset, width, ty) = super::sum_field(&base.ty, variant, field)?;
        let words = super::sum_words(&base.ty)?;
        if ty != result {
            return Err("native sum payload type mismatch".into());
        }
        if let ExprKind::Local(local) = base.kind {
            if self.ty(local)? != &base.ty {
                return Err("native sum payload base type mismatch".into());
            }
            self.read(local)?;
            let Location::Sum(slot, n) = self.loc(local)? else {
                return Err("native payload base is not sum storage".into());
            };
            if n != words {
                return Err("native sum storage mismatch".into());
            }
            let tag = self.b.ins().stack_load(I64, slot, 0);
            self.guard_sum_tag(tag, variant);
            Ok((offset..offset + width)
                .map(|w| self.b.ins().stack_load(I64, slot, (8 * w) as i32))
                .collect())
        } else {
            let cells = self.aggregate(base)?;
            if cells.len() != words {
                return Err("native sum payload base width mismatch".into());
            }
            let tag = *cells.first().ok_or("native sum tag missing")?;
            self.guard_sum_tag(tag, variant);
            cells
                .get(offset..offset + width)
                .map(|v| v.to_vec())
                .ok_or("native sum payload missing".into())
        }
    }

    fn aggregate(&mut self, e: &Expr) -> R<Vec<Value>> {
        // MIR record elements are already laid out in declaration order;
        // source evaluation ordering is established by scalar temporaries
        // emitted during lowering. Whole local copies load every word first.
        use ExprKind as E;
        match (&e.ty, &e.kind) {
            (Ty::Array(..), E::Deref(_)) => {
                let (ptr, len) = self.deref_array(e)?;
                Ok((0..len)
                    .map(|i| self.b.ins().load(I64, MemFlags::new(), ptr, (i * 8) as i32))
                    .collect())
            }

            (Ty::Array(elem, n), E::Array(xs))
                if super::field_scalar(elem)
                    && *n <= MAX_FRAME / 8
                    && xs.len() == *n
                    && xs.iter().all(|x| &x.ty == elem.as_ref()) =>
            {
                xs.iter().map(|x| self.value(x)).collect()
            }
            (Ty::Array(elem, n), E::Array(xs)) if super::record_array(&e.ty) => {
                let layout =
                    e.ty.owned_record_array_layout()
                        .ok_or("native record-array literal layout")?;
                if xs.len() != *n || !xs.iter().all(|x| &x.ty == elem.as_ref()) {
                    return Err("native record-array literal element mismatch".into());
                }
                let mut words = Vec::with_capacity(layout.words);
                for x in xs {
                    let item = self.aggregate(x)?;
                    if item.len() != layout.element_words {
                        return Err("native record-array literal stride mismatch".into());
                    }
                    words.extend(item);
                }
                if words.len() != layout.words {
                    return Err("native record-array literal width mismatch".into());
                }
                Ok(words)
            }
            (Ty::Record { .. }, E::Index(base, i)) => self.record_cell(base, i, &e.ty),
            (Ty::Record { .. }, E::Record(xs)) => {
                let fields = super::record_fields(&e.ty)?;
                if xs.len() != fields.len() || !xs.iter().zip(fields).all(|(x, (_, t))| x.ty == *t)
                {
                    return Err("native record literal does not match declared field layout".into());
                }
                let layout = super::record_layout(&e.ty)?;
                let mut words = Vec::with_capacity(layout.words);
                for (value, field) in xs.iter().zip(&layout.fields) {
                    if words.len() != field.offset {
                        return Err("native record constructor offset mismatch".into());
                    }
                    if super::field_scalar(&value.ty) {
                        if field.words != 1 {
                            return Err("native scalar field width mismatch".into());
                        }
                        words.push(self.value(value)?);
                    } else {
                        let child = self.aggregate(value)?;
                        if child.len() != field.words {
                            return Err("native nested field width mismatch".into());
                        }
                        words.extend(child);
                    }
                }
                if words.len() != layout.words {
                    return Err("native record constructor word count mismatch".into());
                }
                Ok(words)
            }
            (Ty::Record { .. } | Ty::Array(..), E::Field(..)) => self.record_projection(e),
            (Ty::Sum { .. }, E::SumVariant { variant, fields }) => {
                let variants = super::sum_variants(&e.ty)?;
                let layout = super::sum_layout(&e.ty)?;
                let active = &variants
                    .get(*variant)
                    .ok_or("native sum constructor tag outside declaration")?
                    .1;
                if active.len() != fields.len()
                    || !active.iter().zip(fields).all(|(t, e)| *t == e.ty)
                {
                    return Err("native sum constructor payload shape mismatch".into());
                }
                let mut words = vec![self.b.ins().iconst(I64, *variant as i64)];
                for (idx, variant_layout) in layout.variants.iter().enumerate() {
                    for (field_no, field_layout) in variant_layout.fields.iter().enumerate() {
                        if words.len() != field_layout.offset {
                            return Err("native sum constructor offset mismatch".into());
                        }
                        if idx == *variant {
                            let v = &fields[field_no];
                            let cells = if super::field_scalar(&v.ty) {
                                vec![self.value(v)?]
                            } else {
                                self.aggregate(v)?
                            };
                            if cells.len() != field_layout.words {
                                return Err("native sum constructor field width mismatch".into());
                            }
                            words.extend(cells);
                        } else {
                            words.extend(
                                (0..field_layout.words).map(|_| self.b.ins().iconst(I64, 0)),
                            );
                        }
                    }
                }
                if words.len() != layout.words {
                    return Err("native sum constructor layout width mismatch".into());
                }
                Ok(words)
            }
            (
                Ty::Record { .. } | Ty::Array(..) | Ty::Sum { .. },
                E::SumField {
                    base,
                    variant,
                    field,
                },
            ) => self.sum_projection(base, *variant, *field, &e.ty),
            (Ty::Record { .. } | Ty::Array(..) | Ty::Sum { .. }, E::Local(id))
                if self.ty(*id)? == &e.ty =>
            {
                self.read(*id)?;
                let (slot, n) = match (self.loc(*id)?, &e.ty) {
                    (Location::Array(slot, n), Ty::Array(..))
                        if n == super::owned_array_words(&e.ty)? =>
                    {
                        (slot, n)
                    }
                    (Location::Record(slot, n), Ty::Record { .. })
                        if n == super::record_words(&e.ty)? =>
                    {
                        (slot, n)
                    }
                    (Location::Sum(slot, n), Ty::Sum { .. }) if n == super::sum_words(&e.ty)? => {
                        (slot, n)
                    }
                    _ => return Err("native aggregate storage does not match type".into()),
                };
                Ok((0..n)
                    .map(|i| self.b.ins().stack_load(I64, slot, (8 * i) as i32))
                    .collect())
            }
            _ => Err(
                "native aggregate value requires a fixed scalar array/record literal or local"
                    .into(),
            ),
        }
    }

    fn value(&mut self, e: &Expr) -> R<Value> {
        use ExprKind as E;
        match &e.kind {
            E::Int(n) if numeric(&e.ty) => {
                let (lo, hi) = e.ty.integer_bounds().ok_or("integer literal type")?;
                if !(*n >= lo && *n <= hi) {
                    return Err("integer literal out of declared type range".into());
                }
                // Valid signed values cast to a sign-extended canonical word;
                // valid unsigned values preserve all bits (including u64).
                Ok(self.b.ins().iconst(I64, *n as i64))
            }
            E::EnumVariant(tag) => {
                if *tag >= super::enum_variants(&e.ty)?.len() {
                    return Err("native enum variant index outside declaration".into());
                }
                Ok(self.b.ins().iconst(I64, *tag as i64))
            }
            E::Bool(v) if e.ty == Ty::Bool => Ok(self.b.ins().iconst(I64, *v as i64)),
            E::Unit if e.ty == Ty::Unit => Ok(self.b.ins().iconst(I64, 0)),
            E::Local(n) if self.ty(*n)? == &e.ty => {
                self.read(*n)?;
                let Location::Scalar(var) = self.loc(*n)? else {
                    return Err("array in scalar context".into());
                };
                Ok(self.b.use_var(var))
            }
            E::Cast(operand) => {
                let (from_lo, from_hi) = operand
                    .ty
                    .integer_bounds()
                    .ok_or("native cast source must be an integer")?;
                let (to_lo, to_hi) =
                    e.ty.integer_bounds()
                        .ok_or("native cast destination must be an integer")?;
                let value = self.value(operand)?;
                // No bit operation is needed to change the type of a
                // representable canonical word. When necessary, compare in
                // the *source* ordering before admitting the unchanged value.
                if !self.fits_value(&e.ty, operand) {
                    let signed = operand.ty.is_signed_integer();
                    if from_lo < to_lo {
                        let cc = if signed {
                            IntCC::SignedLessThan
                        } else {
                            IntCC::UnsignedLessThan
                        };
                        let bad = self.b.ins().icmp_imm(cc, value, to_lo as i64);
                        self.b.ins().trapnz(bad, TRAP);
                    }
                    if from_hi > to_hi {
                        let cc = if signed {
                            IntCC::SignedGreaterThan
                        } else {
                            IntCC::UnsignedGreaterThan
                        };
                        let bad = self.b.ins().icmp_imm(cc, value, to_hi as i64);
                        self.b.ins().trapnz(bad, TRAP);
                    }
                }
                Ok(value)
            }
            E::Unary(UnOp::Not, x) if e.ty == Ty::Bool && x.ty == Ty::Bool => {
                let a = self.value(x)?;
                Ok(self.b.ins().bxor_imm(a, 1))
            }
            E::Unary(UnOp::BitNot, x) if e.ty == x.ty && x.ty.is_integer() => {
                let input = self.value(x)?;
                let word = self.b.ins().bnot(input);
                self.canonical_bit_word(word, &e.ty)
            }
            E::Unary(UnOp::Neg, x) if e.ty.is_signed_integer() && e.ty == x.ty => {
                let a = self.value(x)?;
                if !self.fits(e) {
                    let (lo, _) = e.ty.integer_bounds().ok_or("noninteger negation")?;
                    let bad = self.b.ins().icmp_imm(IntCC::Equal, a, lo as i64);
                    self.b.ins().trapnz(bad, TRAP);
                }
                Ok(self.b.ins().ineg(a))
            }
            E::Binary(op, x, y) => self.binary(e, *op, x, y),
            E::SumTag(base) => {
                let words = super::sum_words(&base.ty)?;
                if e.ty != Ty::U64 {
                    return Err("native sum tag type mismatch".into());
                }
                if let E::Local(local) = base.kind {
                    if self.ty(local)? != &base.ty {
                        return Err("native sum tag base type mismatch".into());
                    }
                    self.read(local)?;
                    let Location::Sum(slot, n) = self.loc(local)? else {
                        return Err("native tag base is not sum storage".into());
                    };
                    if n != words {
                        return Err("native sum storage mismatch".into());
                    }
                    Ok(self.b.ins().stack_load(I64, slot, 0))
                } else {
                    self.aggregate(base)?
                        .first()
                        .copied()
                        .ok_or("native sum tag missing".into())
                }
            }
            E::SumField {
                base,
                variant,
                field,
            } => {
                if !super::field_scalar(&e.ty) {
                    return Err("native scalar payload access requires scalar field".into());
                }
                let values = self.sum_projection(base, *variant, *field, &e.ty)?;
                if values.len() != 1 {
                    return Err("native scalar sum field width mismatch".into());
                }
                Ok(values[0])
            }
            E::Field(..) => {
                if !super::field_scalar(&e.ty) {
                    return Err("native scalar projection requires a scalar leaf field".into());
                }
                let cells = self.record_projection(e)?;
                if cells.len() != 1 {
                    return Err("native scalar projection width mismatch".into());
                }
                Ok(cells[0])
            }
            // Runtime lexical slices must already be lowered to a checked
            // backing-array access. The logical accessor is not a request to
            // synthesize pointer arithmetic or drop a missing runtime guard.
            E::SliceIndex { .. } => {
                Err("specification-only slice index cannot execute natively".into())
            }
            E::Index(base, i) if matches!(base.ty, Ty::Slice(_)) => {
                if !matches!(&base.ty,Ty::Slice(element) if element.as_ref()==&e.ty && super::field_scalar(element))
                    || i.ty != Ty::U64
                {
                    return Err("ill-typed native slice index".into());
                }
                let addr = self.slice_index_address(base, i)?;
                Ok(self.b.ins().load(I64, MemFlags::new(), addr, 0))
            }
            E::Index(base, i) => {
                let Ty::Array(inner, n) = &base.ty else {
                    return Err("indexing non-array".into());
                };
                if inner.as_ref() != &e.ty || !super::field_scalar(inner) || !wide_index(&i.ty) {
                    return Err("ill-typed index".into());
                }
                if let E::Local(local) = base.kind {
                    if self.ty(local)? != &base.ty {
                        return Err("invalid index base local".into());
                    }
                    self.read(local)?;
                    let p = self.address(local, i)?;
                    Ok(self.b.ins().load(I64, MemFlags::new(), p, 0))
                } else if let Some((slot, offset, width)) = self.record_storage(base)? {
                    if width != *n {
                        return Err("native array-field projection length mismatch".into());
                    }
                    let addr = self.record_array_address(slot, offset, width, i)?;
                    Ok(self.b.ins().load(I64, MemFlags::new(), addr, 0))
                } else if matches!(base.kind, E::Deref(_)) {
                    // A shared reference read loads only the addressed cell:
                    // no array materialization or aliasable reference value.
                    let (ptr, len) = self.deref_array(base)?;
                    let addr = self.index_address(ptr, len, i)?;
                    Ok(self.b.ins().load(I64, MemFlags::new(), addr, 0))
                } else {
                    // Evaluate a by-value literal in element order, then its
                    // index. Use a register selection rather than allocating
                    // another array slot. Unlike a pointer access, each select
                    // is independently safe even when the proof is unavailable.
                    let items = self.aggregate(base)?;
                    let index = self.value(i)?;
                    let admitted = self
                        .facts
                        .iter()
                        .any(|(k, p)| *k == CheckKind::Bounds && bounds(p, i, *n));
                    if !admitted || items.is_empty() {
                        let ok = self
                            .b
                            .ins()
                            .icmp_imm(IntCC::UnsignedLessThan, index, *n as i64);
                        self.b.ins().trapz(ok, TRAP);
                    }
                    let mut selected = self.b.ins().iconst(I64, 0);
                    for (j, v) in items.into_iter().enumerate() {
                        let matched = self.b.ins().icmp_imm(IntCC::Equal, index, j as i64);
                        selected = self.b.ins().select(matched, v, selected);
                    }
                    Ok(selected)
                }
            }
            E::Len(a) if e.ty == Ty::U64 && matches!(a.ty, Ty::Slice(_)) => {
                let (_, len) = self.deref_slice(a)?;
                Ok(len)
            }
            E::Len(a) if e.ty == Ty::U64 => {
                let Ty::Array(_, n) = &a.ty else {
                    return Err("len on non-array".into());
                };
                // Evaluate the argument even though the length is known.
                match &a.kind {
                    E::Local(id) if self.ty(*id)? == &a.ty => self.read(*id)?,
                    E::Deref(_) => {
                        self.deref_array(a)?;
                    }
                    E::Field(..) => {
                        if let Some((_, _, width)) = self.record_storage(a)? {
                            if width != super::owned_array_words(&a.ty)? {
                                return Err("native array-field length storage mismatch".into());
                            }
                        } else {
                            self.aggregate(a)?;
                        }
                    }
                    _ => {
                        self.aggregate(a)?;
                    }
                }
                Ok(self.b.ins().iconst(I64, *n as i64))
            }
            _ => Err("unsupported or ill-typed native value expression".into()),
        }
    }
    fn guard_sum_tag(&mut self, tag: Value, variant: usize) {
        let active = self.b.ins().icmp_imm(IntCC::Equal, tag, variant as i64);
        self.b.ins().trapz(active, TRAP);
    }

    fn fits(&self, e: &Expr) -> bool {
        self.fits_value(&e.ty, e)
    }

    fn fits_value(&self, target: &Ty, operand: &Expr) -> bool {
        self.facts.iter().any(|(k, p)| {
            *k == CheckKind::Overflow
                && matches!(&p.kind, ExprKind::Fits{ty,value} if ty==target && value.as_ref()==operand)
        })
    }

    /// Fallback guard after checked machine-word arithmetic. Narrow signed
    /// words are represented canonically by sign extension, and narrow
    /// unsigned words by zero extension; truncation is never a cast.
    fn guard_range(&mut self, value: Value, ty: &Ty) -> R<()> {
        let (lo, hi) = ty.integer_bounds().ok_or("noninteger arithmetic result")?;
        if matches!(ty, Ty::I64 | Ty::U64) {
            return Ok(());
        }
        if ty.is_signed_integer() {
            let below = self
                .b
                .ins()
                .icmp_imm(IntCC::SignedLessThan, value, lo as i64);
            let above = self
                .b
                .ins()
                .icmp_imm(IntCC::SignedGreaterThan, value, hi as i64);
            let bad = self.b.ins().bor(below, above);
            self.b.ins().trapnz(bad, TRAP);
        } else {
            let bad = self
                .b
                .ins()
                .icmp_imm(IntCC::UnsignedGreaterThan, value, hi as i64);
            self.b.ins().trapnz(bad, TRAP);
        }
        Ok(())
    }

    /// Reinterpret a finite-word bit operation in the declared integer type.
    /// Unlike ordinary checked arithmetic, high bits are intentionally
    /// discarded by bit operations; sign-extension restores the canonical
    /// 64-bit carrier for a narrow signed result.
    fn canonical_bit_word(&mut self, word: Value, ty: &Ty) -> R<Value> {
        let width = ty
            .integer_width()
            .ok_or("native bitwise result must be integer")?;
        if width == 64 {
            return Ok(word);
        }
        if ty.is_signed_integer() {
            let count = i64::from(64 - width);
            let low = self.b.ins().ishl_imm(word, count);
            Ok(self.b.ins().sshr_imm(low, count))
        } else {
            let mask = ((1u64 << width) - 1) as i64;
            Ok(self.b.ins().band_imm(word, mask))
        }
    }

    fn shift_word(&mut self, e: &Expr, op: BinOp, x: &Expr, count: &Expr) -> R<Value> {
        let width =
            x.ty.integer_width()
                .ok_or("native shift left operand must be integer")?;
        if e.ty != x.ty || count.ty != Ty::U64 {
            return Err("native shift requires exact result type and u64 count".into());
        }
        let left = self.value(x)?;
        let right = self.value(count)?;
        // The hardware masks shift counts. Independently validate the full
        // count before ever issuing a shift, even when a matching proof is
        // admitted. In particular 64 and larger must not act like zero.
        let ok = self
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThan, right, i64::from(width));
        self.b.ins().trapz(ok, TRAP);
        let value = match op {
            BinOp::Shl => self.b.ins().ishl(left, right),
            BinOp::Shr if x.ty.is_signed_integer() => self.b.ins().sshr(left, right),
            BinOp::Shr => self.b.ins().ushr(left, right),
            _ => return Err("native shift operation expected".into()),
        };
        self.canonical_bit_word(value, &e.ty)
    }

    fn binary(&mut self, e: &Expr, op: BinOp, x: &Expr, y: &Expr) -> R<Value> {
        use BinOp::*;
        if matches!(op, Shl | Shr) {
            return self.shift_word(e, op, x, y);
        }
        if x.ty != y.ty {
            return Err("binary operand type mismatch".into());
        }
        // Short-circuit operators must be lowered to CFG. An eager instruction
        // would incorrectly evaluate a trapping right-hand expression.
        if matches!(op, And | Or) {
            return Err("runtime logical operator was not lowered to short-circuit CFG".into());
        }
        if matches!(x.ty, Ty::Sum { .. }) {
            if !matches!(op, Eq | Ne) || e.ty != Ty::Bool || !super::sum_layout(&x.ty)?.scalar_only
            {
                return Err("native sums support only exact nominal equality/inequality".into());
            }
            let lhs = self.aggregate(x)?;
            let rhs = self.aggregate(y)?;
            let len = super::sum_words(&x.ty)?;
            if lhs.len() != len || rhs.len() != len {
                return Err("native sum equality shape mismatch".into());
            }
            let mut equal = self.b.ins().iconst(cranelift_codegen::ir::types::I8, 1);
            for (a, b) in lhs.into_iter().zip(rhs) {
                let cell_equal = self.b.ins().icmp(IntCC::Equal, a, b);
                equal = self.b.ins().band(equal, cell_equal);
            }
            if op == Ne {
                equal = self.b.ins().bxor_imm(equal, 1);
            }
            return Ok(self.b.ins().uextend(I64, equal));
        }
        let a = self.value(x)?;
        let b = self.value(y)?;
        let signed = x.ty.is_signed_integer();
        match op {
            BitAnd | BitOr | BitXor if e.ty == x.ty && x.ty.is_integer() => {
                let word = match op {
                    BitAnd => self.b.ins().band(a, b),
                    BitOr => self.b.ins().bor(a, b),
                    _ => self.b.ins().bxor(a, b),
                };
                self.canonical_bit_word(word, &e.ty)
            }
            Add | Sub | Mul if e.ty == x.ty && numeric(&x.ty) => {
                if self.fits(e) {
                    return Ok(match op {
                        Add => self.b.ins().iadd(a, b),
                        Sub => self.b.ins().isub(a, b),
                        _ => self.b.ins().imul(a, b),
                    });
                }
                let (v, overflow) = match (op, signed) {
                    (Add, true) => self.b.ins().sadd_overflow(a, b),
                    (Add, false) => self.b.ins().uadd_overflow(a, b),
                    (Sub, true) => self.b.ins().ssub_overflow(a, b),
                    (Sub, false) => self.b.ins().usub_overflow(a, b),
                    (Mul, true) => self.b.ins().smul_overflow(a, b),
                    _ => self.b.ins().umul_overflow(a, b),
                };
                self.b.ins().trapnz(overflow, TRAP);
                self.guard_range(v, &e.ty)?;
                Ok(v)
            }
            Div | Rem if e.ty == x.ty && numeric(&x.ty) => {
                // In particular CLIF srem(MIN,-1) is zero, unlike MIR's trap.
                self.b.ins().trapz(b, TRAP);
                if signed {
                    let (lo, _) = x.ty.integer_bounds().ok_or("noninteger division")?;
                    let min = self.b.ins().icmp_imm(IntCC::Equal, a, lo as i64);
                    let neg1 = self.b.ins().icmp_imm(IntCC::Equal, b, -1);
                    let bad = self.b.ins().band(min, neg1);
                    self.b.ins().trapnz(bad, TRAP);
                }
                Ok(match (op, signed) {
                    (Div, true) => self.b.ins().sdiv(a, b),
                    (Div, false) => self.b.ins().udiv(a, b),
                    (Rem, true) => self.b.ins().srem(a, b),
                    _ => self.b.ins().urem(a, b),
                })
            }
            Eq | Ne | Lt | Le | Gt | Ge
                if e.ty == Ty::Bool
                    && (numeric(&x.ty) || (scalar(&x.ty) && matches!(op, Eq | Ne))) =>
            {
                let cc = match (op, signed) {
                    (Eq, _) => IntCC::Equal,
                    (Ne, _) => IntCC::NotEqual,
                    (Lt, true) => IntCC::SignedLessThan,
                    (Lt, false) => IntCC::UnsignedLessThan,
                    (Le, true) => IntCC::SignedLessThanOrEqual,
                    (Le, false) => IntCC::UnsignedLessThanOrEqual,
                    (Gt, true) => IntCC::SignedGreaterThan,
                    (Gt, false) => IntCC::UnsignedGreaterThan,
                    (Ge, true) => IntCC::SignedGreaterThanOrEqual,
                    _ => IntCC::UnsignedGreaterThanOrEqual,
                };
                let c = self.b.ins().icmp(cc, a, b);
                Ok(self.b.ins().uextend(I64, c))
            }
            _ => Err("unsupported native binary operation".into()),
        }
    }
}

fn bounds(p: &Expr, i: &Expr, n: usize) -> bool {
    let ExprKind::Binary(BinOp::And, left, right) = &p.kind else {
        return false;
    };
    let side = |s: &Expr, op, num| matches!(&s.kind,ExprKind::Binary(o,v,c) if *o==op && s.ty==Ty::Bool && v.as_ref()==i && c.ty==i.ty && c.kind==ExprKind::Int(num));
    side(left, BinOp::Ge, 0) && side(right, BinOp::Lt, n as i128)
}

// Only the precise dynamic-length predicate for this referent and index
// permits eliminating its native relative guard. No backing-bound or cap
// certificate authorizes a relative slice index.
fn slice_bounds(p: &Expr, base: &Expr, i: &Expr) -> bool {
    p.ty == Ty::Bool
        && i.ty == Ty::U64
        && matches!(&p.kind,ExprKind::Binary(BinOp::Lt,left,right)
        if left.as_ref()==i && right.ty==Ty::U64 &&
        matches!(&right.kind,ExprKind::Len(value) if value.as_ref()==base))
}

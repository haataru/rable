//! Native reference ABI boundary. Only fixed-array references and bounded slices can
//! cross a private call. This is separate from the verifier's logical snapshot
//! representation: it prevents raw pointer values from becoming source values.
use rable_mir::{Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
enum Use {
    Value,
    Call,
    Deref,
    SliceBase,
}
type Node<'a> = (&'a Expr, Use, bool);

fn is_reference(ty: &Ty) -> bool {
    ty.borrowed_array().is_some() || ty.borrowed_slice().is_some()
}

fn slice_owner(reference: &Ty, owner: &rable_mir::Local) -> bool {
    reference
        .borrowed_slice()
        .is_some_and(|(element, exclusive)| {
            matches!(&owner.ty,Ty::Array(t,n) if t.as_ref()==element && *n<=256)
                && (!exclusive || owner.mutable)
        })
}

fn array_matches(reference: &Ty, array: &Ty) -> bool {
    reference.borrowed_array().is_some_and(
        |(element, len, _)| matches!(array,Ty::Array(t,n) if t.as_ref()==element && *n==len),
    )
}

/// The pure subslice profile consumes only captured immutable u64
/// coordinates (or canonical u64 literals in a concrete MIR program).
fn captured_extent(f: &Function, e: &Expr) -> bool {
    e.ty == Ty::U64
        && match &e.kind {
            ExprKind::Local(id) => f
                .locals
                .get(*id)
                .is_some_and(|l| l.ty == Ty::U64 && !l.mutable),
            ExprKind::Int(n) => u64::try_from(*n).is_ok(),
            _ => false,
        }
}

/// The child has the exact type and origin of a live dynamic slice
/// parameter with the same shared/exclusive mode. No owned-array slot
/// or descriptor-shaped local can serve as its parent.
pub(super) fn validate_subslice(
    f: &Function,
    ty: &Ty,
    parent: usize,
    start: &Expr,
    len: &Expr,
    exclusive: bool,
) -> Result<(), String> {
    if ty
        .borrowed_slice()
        .is_none_or(|(_, mode)| mode != exclusive)
        || !f.params.contains(&parent)
        || f.locals
            .get(parent)
            .is_none_or(|l| &l.ty != ty || l.mutable)
        || !captured_extent(f, start)
        || !captured_extent(f, len)
    {
        return Err(
            "native subslice requires an exact immutable parameter mode and captured u64 extent"
                .into(),
        );
    }
    Ok(())
}

/// Validate explicit pointer expressions even in dead MIR. Every external
/// entry is separately restricted to a closed, parameterless scalar function.
pub(super) fn validate(p: &Program) -> Result<(), String> {
    let mut budget = 4_000_000usize;
    for f in &p.functions {
        if matches!(f.ret, Ty::Ref { .. } | Ty::Slice(_)) {
            return Err("native reference result is forbidden".into());
        }
        for (i, l) in f.locals.iter().enumerate() {
            if matches!(l.ty, Ty::Slice(_)) {
                return Err("unsized native slice local is forbidden".into());
            }
            if matches!(l.ty, Ty::Ref { .. })
                && (!is_reference(&l.ty)
                    || !f.params.contains(&i)
                    || l.mutable
                    || !f.total
                    || f.name == "main")
            {
                return Err(
                    "native reference must be an immutable internal total-function parameter"
                        .into(),
                );
            }
        }
        let mut roots = Vec::<Node<'_>>::new();
        roots.extend(
            f.requires
                .iter()
                .chain(&f.ensures)
                .map(|e| (e, Use::Value, true)),
        );
        for bb in &f.blocks {
            roots.extend(
                bb.invariants
                    .iter()
                    .chain(&bb.decreases)
                    .map(|e| (e, Use::Value, true)),
            );
            for stmt in &bb.statements {
                match stmt {
                    Statement::Call { dest, args, .. } => {
                        if f.locals
                            .get(*dest)
                            .is_some_and(|l| matches!(l.ty, Ty::Ref { .. }))
                        {
                            return Err("native call cannot store a reference".into());
                        }
                        validate_aliases(f, args)?;
                        roots.extend(args.iter().map(|e| (e, Use::Call, false)));
                    }
                    Statement::Assign { place, value } => {
                        match place {
                            Place::DerefIndex { local, index } => {
                                let parameter = f
                                    .locals
                                    .get(*local)
                                    .ok_or("invalid native reference store local")?;
                                let (element, exclusive, valid_index) = if let Some((
                                    element,
                                    _,
                                    exclusive,
                                )) =
                                    parameter.ty.borrowed_array()
                                {
                                    (element, exclusive, matches!(index.ty, Ty::I64 | Ty::U64))
                                } else if let Some((element, exclusive)) =
                                    parameter.ty.borrowed_slice()
                                {
                                    (element, exclusive, index.ty == Ty::U64)
                                } else {
                                    return Err("native reference store must target an array or slice reference".into());
                                };
                                if !exclusive
                                    || !f.params.contains(local)
                                    || parameter.mutable
                                    || &value.ty != element
                                    || !valid_index
                                {
                                    return Err("native reference store requires an exact exclusive parameter and typed cell".into());
                                }
                                roots.push((index, Use::Value, false));
                            }
                            Place::Index { local, .. }
                            | Place::Field { local, .. }
                            | Place::FieldIndex { local, .. }
                            | Place::Local(local)
                                if f.locals
                                    .get(*local)
                                    .is_some_and(|l| matches!(l.ty, Ty::Ref { .. })) =>
                            {
                                return Err(
                                    "native reference binding cannot be assigned or indexed".into(),
                                );
                            }
                            Place::Index { index, .. } | Place::FieldIndex { index, .. } => {
                                roots.push((index, Use::Value, false))
                            }
                            Place::Local(_) | Place::Field { .. } => {}
                        }
                        roots.push((value, Use::Value, false));
                    }
                    Statement::Check { predicate, .. } => roots.push((predicate, Use::Value, true)),
                }
            }
            match &bb.terminator {
                Terminator::Branch { condition, .. } => roots.push((condition, Use::Value, false)),
                Terminator::Return(e) => roots.push((e, Use::Value, false)),
                _ => {}
            }
        }
        while let Some((e, usage, spec)) = roots.pop() {
            budget = budget
                .checked_sub(1)
                .ok_or("native reference validation expression budget")?;
            validate_node(f, e, usage, spec, &mut roots)?;
        }
    }
    Ok(())
}

// A direct exclusive child reserves its whole parent for the rest of the
// argument list. A previously captured scalar local is not a parent access.
fn reject_suspended(
    expr: &Expr,
    suspended: &BTreeSet<usize>,
    budget: &mut usize,
) -> Result<(), String> {
    use ExprKind as E;
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        *budget = budget
            .checked_sub(1)
            .ok_or("native suspended parent scan budget")?;
        let origin = match &e.kind {
            E::Local(id) | E::Old(id) | E::Borrow { local: id, .. } => Some(*id),
            E::BorrowSlice { local, start, len }
            | E::BorrowSharedSubslice {
                parent: local,
                start,
                len,
            }
            | E::BorrowExclusiveSubslice {
                parent: local,
                start,
                len,
            } => {
                stack.extend([start.as_ref(), len.as_ref()]);
                Some(*local)
            }
            E::Binary(_, a, b) | E::Index(a, b) | E::ValueEq(a, b) => {
                stack.extend([a.as_ref(), b.as_ref()]);
                None
            }
            E::Unary(_, a)
            | E::Cast(a)
            | E::Field(a, _)
            | E::Len(a)
            | E::Deref(a)
            | E::SumTag(a) => {
                stack.push(a);
                None
            }
            E::SumField { base, .. } => {
                stack.push(base);
                None
            }
            E::Fits { value, .. } => {
                stack.push(value);
                None
            }
            E::SliceIndex {
                base,
                start,
                len,
                index,
            } => {
                stack.extend([base.as_ref(), start.as_ref(), len.as_ref(), index.as_ref()]);
                None
            }
            E::Record(xs) | E::Array(xs) | E::SumVariant { fields: xs, .. } => {
                stack.extend(xs);
                None
            }
            E::Quantifier {
                lower, upper, body, ..
            } => {
                stack.extend([lower.as_ref(), upper.as_ref(), body.as_ref()]);
                None
            }
            E::Int(_) | E::Bool(_) | E::Unit | E::Result | E::EnumVariant(_) => None,
        };
        if origin.is_some_and(|id| suspended.contains(&id)) {
            return Err("native call accesses a suspended exclusive subslice parent".into());
        }
    }
    Ok(())
}
// A reference can originate only from an owned stack slot or a reference
// parameter. Incoming parameters are pairwise non-aliasing whenever any is
// exclusive, inductively checked at every internal call from a closed entry.
pub(super) fn validate_aliases(f: &Function, args: &[Expr]) -> Result<(), String> {
    let mut origins = BTreeMap::new();
    let mut suspended = BTreeSet::new();
    let mut remaining = 4_000_000usize;
    for arg in args {
        if !suspended.is_empty() {
            reject_suspended(arg, &suspended, &mut remaining)?;
        }
        let Ty::Ref { .. } = arg.ty else { continue };
        let mode = if let Some((_, _, mode)) = arg.ty.borrowed_array() {
            mode
        } else if let Some((_, mode)) = arg.ty.borrowed_slice() {
            mode
        } else {
            return Err("unsupported native argument reference".into());
        };
        let origin = match &arg.kind {
            ExprKind::Borrow { local, mutable } if *mutable == mode => {
                let owner = f.locals.get(*local).ok_or("invalid native borrow owner")?;
                if !array_matches(&arg.ty, &owner.ty) || (mode && !owner.mutable) {
                    return Err("invalid native reference owner or mode".into());
                }
                *local
            }
            ExprKind::BorrowSlice { local, start, len } => {
                let owner = f.locals.get(*local).ok_or("invalid native slice owner")?;
                if !slice_owner(&arg.ty, owner) || start.ty != Ty::U64 || len.ty != Ty::U64 {
                    return Err("invalid native slice owner or extent type".into());
                }
                *local
            }
            ExprKind::BorrowSharedSubslice { parent, start, len }
            | ExprKind::BorrowExclusiveSubslice { parent, start, len } => {
                let exclusive = matches!(arg.kind, ExprKind::BorrowExclusiveSubslice { .. });
                validate_subslice(f, &arg.ty, *parent, start, len, exclusive)?;
                if exclusive {
                    suspended.insert(*parent);
                }
                *parent
            }
            ExprKind::Local(n)
                if f.params.contains(n)
                    && f.locals
                        .get(*n)
                        .is_some_and(|l| l.ty == arg.ty && !l.mutable) =>
            {
                *n
            }
            _ => return Err("invalid native reference origin".into()),
        };
        if let Some(previous) = origins.insert(origin, mode)
            && (previous || mode)
        {
            return Err("native call has aliased exclusive reference arguments".into());
        }
    }
    Ok(())
}

fn validate_node<'a>(
    f: &Function,
    e: &'a Expr,
    usage: Use,
    spec: bool,
    roots: &mut Vec<Node<'a>>,
) -> Result<(), String> {
    use ExprKind as E;
    if matches!(e.ty, Ty::Ref { .. }) {
        if !is_reference(&e.ty) {
            return Err("unsupported native reference shape".into());
        }
        match (&e.kind, usage) {
            (E::Borrow { mutable, local }, Use::Call) if !spec => {
                let owner = f.locals.get(*local).ok_or("invalid native borrow owner")?;
                if e.ty
                    .borrowed_array()
                    .is_none_or(|(_, _, mode)| mode != *mutable)
                    || !array_matches(&e.ty, &owner.ty)
                    || (*mutable && !owner.mutable)
                {
                    return Err("native borrow must reference an exact owned array".into());
                }
            }
            (E::BorrowSlice { local, start, len }, Use::Call) if !spec => {
                let owner = f.locals.get(*local).ok_or("invalid native slice owner")?;
                if !slice_owner(&e.ty, owner) || start.ty != Ty::U64 || len.ty != Ty::U64 {
                    return Err(
                        "native slice borrow requires exact owned array and u64 extent".into(),
                    );
                }
            }
            (
                E::BorrowSharedSubslice { parent, start, len }
                | E::BorrowExclusiveSubslice { parent, start, len },
                Use::Call,
            ) if !spec => {
                validate_subslice(
                    f,
                    &e.ty,
                    *parent,
                    start,
                    len,
                    matches!(e.kind, E::BorrowExclusiveSubslice { .. }),
                )?;
            }
            (E::Local(n), Use::Call | Use::Deref) | (E::Old(n), Use::Deref)
                if matches!(e.kind, E::Local(_)) || spec =>
            {
                if !f.params.contains(n)
                    || f.locals.get(*n).is_none_or(|l| l.ty != e.ty || l.mutable)
                {
                    return Err("native reference use must be an exact parameter".into());
                }
            }
            _ => {
                return Err("native reference cannot escape a call argument or dereference".into());
            }
        }
    }
    if let Ty::Slice(element) = &e.ty
        && (!matches!(usage, Use::SliceBase)
            || !matches!(&e.kind, E::Deref(x) if x.ty.borrowed_slice().is_some_and(|(e,_)|e==element.as_ref())))
    {
        return Err(
            "native unsized slice is only admissible as exact dereferenced Index or Len base"
                .into(),
        );
    }
    let mut child = |x: &'a Expr| roots.push((x, Use::Value, spec));
    match &e.kind {
        E::ValueEq(..) => {
            return Err(
                "owned value equality is proof-only; native admission is not implemented".into(),
            );
        }
        E::Borrow { .. }
        | E::BorrowSlice { .. }
        | E::BorrowSharedSubslice { .. }
        | E::BorrowExclusiveSubslice { .. }
            if !matches!(e.ty, Ty::Ref { .. }) =>
        {
            return Err("native borrow requires a reference type".into());
        }
        E::Local(n) | E::Old(n)
            if f.locals
                .get(*n)
                .is_some_and(|l| matches!(l.ty, Ty::Ref { .. }) && l.ty != e.ty) =>
        {
            return Err("native reference parameter cannot be retyped".into());
        }
        E::Deref(x) => {
            if !array_matches(&x.ty, &e.ty)
                && !matches!(&e.ty,Ty::Slice(element) if x.ty.borrowed_slice().is_some_and(|(e,_)|e==element.as_ref()))
            {
                return Err("native dereference requires exact array reference type".into());
            }
            roots.push((x, Use::Deref, spec));
        }
        E::BorrowSlice { start, len, .. }
        | E::BorrowSharedSubslice { start, len, .. }
        | E::BorrowExclusiveSubslice { start, len, .. } => {
            child(start);
            child(len);
        }
        E::Index(a, b) if matches!(a.ty, Ty::Slice(_)) => {
            if !matches!(&a.ty,Ty::Slice(elem) if elem.as_ref()==&e.ty) || b.ty != Ty::U64 {
                return Err("invalid native slice index or result type".into());
            }
            child(b);
            roots.push((a, Use::SliceBase, spec));
        }
        E::Len(a) if matches!(a.ty, Ty::Slice(_)) => {
            if e.ty != Ty::U64 {
                return Err("native slice length must be u64".into());
            }
            roots.push((a, Use::SliceBase, spec));
        }
        E::Binary(_, a, b) | E::Index(a, b) => {
            child(a);
            child(b);
        }
        E::Unary(_, x) | E::Cast(x) | E::Field(x, _) | E::Len(x) | E::SumTag(x) => child(x),
        E::SumField { base, .. } => child(base),
        E::SliceIndex {
            base,
            start,
            len,
            index,
        } => {
            child(base);
            child(start);
            child(len);
            child(index);
        }
        E::Record(xs) | E::Array(xs) | E::SumVariant { fields: xs, .. } => {
            for x in xs {
                child(x);
            }
        }
        E::Quantifier {
            lower, upper, body, ..
        } => {
            child(lower);
            child(upper);
            child(body);
        }
        E::Fits { value, .. } => child(value),
        _ => {}
    }
    Ok(())
}

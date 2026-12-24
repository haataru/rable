//! Native reference ABI boundary. Only immutable whole-array references can
//! cross a private call. This is separate from the verifier's logical snapshot
//! representation: it prevents raw pointer values from becoming source values.
use rable_mir::{Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty};

#[derive(Clone, Copy)]
enum Use {
    Value,
    Call,
    Deref,
}
type Node<'a> = (&'a Expr, Use, bool);

fn array_matches(reference: &Ty, array: &Ty) -> bool {
    reference.shared_array().is_some_and(
        |(element, len)| matches!(array,Ty::Array(t,n) if t.as_ref()==element && *n==len),
    )
}

/// Validate explicit pointer expressions even in dead MIR. Every external
/// entry is separately restricted to a closed, parameterless scalar function.
pub(super) fn validate(p: &Program) -> Result<(), String> {
    let mut budget = 4_000_000usize;
    for f in &p.functions {
        if matches!(f.ret, Ty::Ref { .. }) {
            return Err("native reference result is forbidden".into());
        }
        for (i, l) in f.locals.iter().enumerate() {
            if matches!(l.ty, Ty::Ref { .. })
                && (l.ty.shared_array().is_none()
                    || !f.params.contains(&i)
                    || l.mutable
                    || !f.total
                    || f.name == "main")
            {
                return Err("native shared array reference must be an immutable internal total-function parameter".into());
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
                        roots.extend(args.iter().map(|e| (e, Use::Call, false)));
                    }
                    Statement::Assign { place, value } => {
                        let n = match place {
                            Place::Local(n) => *n,
                            Place::Index { local, index } | Place::DerefIndex { local, index } => {
                                roots.push((index, Use::Value, false));
                                *local
                            }
                        };
                        if f.locals
                            .get(n)
                            .is_some_and(|l| matches!(l.ty, Ty::Ref { .. }))
                        {
                            return Err(
                                "native shared reference cannot be assigned or written through"
                                    .into(),
                            );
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

fn validate_node<'a>(
    f: &Function,
    e: &'a Expr,
    usage: Use,
    spec: bool,
    roots: &mut Vec<Node<'a>>,
) -> Result<(), String> {
    use ExprKind as E;
    if matches!(e.ty, Ty::Ref { .. }) {
        if e.ty.shared_array().is_none() {
            return Err("unsupported native reference shape".into());
        }
        match (&e.kind, usage) {
            (
                E::Borrow {
                    mutable: false,
                    local,
                },
                Use::Call,
            ) if !spec => {
                let owner = f.locals.get(*local).ok_or("invalid native borrow owner")?;
                if !array_matches(&e.ty, &owner.ty) {
                    return Err("native borrow must reference an exact owned array".into());
                }
            }
            (E::Local(n), Use::Call | Use::Deref) | (E::Old(n), Use::Deref)
                if matches!(e.kind, E::Local(_)) || spec =>
            {
                if !f.params.contains(n)
                    || f.locals.get(*n).is_none_or(|l| l.ty != e.ty || l.mutable)
                {
                    return Err("native reference use must be an exact shared parameter".into());
                }
            }
            _ => {
                return Err(
                    "native shared reference cannot escape a call argument or dereference".into(),
                );
            }
        }
    }
    let mut child = |x: &'a Expr| roots.push((x, Use::Value, spec));
    match &e.kind {
        E::Borrow { .. } if !matches!(e.ty, Ty::Ref { .. }) => {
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
            if !array_matches(&x.ty, &e.ty) {
                return Err("native dereference requires exact shared-array reference type".into());
            }
            roots.push((x, Use::Deref, spec));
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

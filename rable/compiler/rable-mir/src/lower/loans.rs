//! Nonescaping lexical loans, including bounded slices. A loan reserves one whole, preexisting
//! location for its entire life; there are no reference-valued runtime slots.
//! Thus every admitted dereference can be replaced by its target local after
//! checking conflicts. No pointer alias assumptions are delegated to codegen.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Binding {
    Value(LocalId),
    /// Immutable private value parameter representing a source shared borrow.
    SnapshotRef(LocalId),
    ExclusiveOwnedRef {
        input: LocalId,
        target: LocalId,
    },
    Loan {
        target: LocalId,
        exclusive: bool,
    },
    Slice {
        target: LocalId,
        exclusive: bool,
        start: LocalId,
        len: LocalId,
    },
}

impl Builder<'_> {
    // Includes loans whose binding names are temporarily shadowed. Those
    // names can be used again after the inner scope exits: hiding != dropping.
    pub(super) fn direct_access(&self, id: LocalId, write: bool, span: Span) -> R<()> {
        if write && self.range_indices.contains(&id) {
            return Err(error(span, "cannot mutate immutable range loop binding"));
        }
        self.transient_access(id, write, span)?;
        for b in self.scopes.iter().flat_map(|s| s.values()) {
            if let Binding::Loan { target, exclusive }
            | Binding::Slice {
                target, exclusive, ..
            } = *b
                && target == id
                && (exclusive || write)
            {
                return Err(error(
                    span,
                    format!(
                        "'{}' has a live {} loan",
                        self.f.locals[id].name,
                        if exclusive { "exclusive" } else { "shared" }
                    ),
                ));
            }
        }
        Ok(())
    }
    pub(super) fn declare_loan(
        &mut self,
        name: &str,
        exclusive: bool,
        value: &ast::Expr,
        annotation: Option<&ast::Type>,
        span: Span,
    ) -> R<()> {
        if self.scopes.last().unwrap().contains_key(name) {
            return Err(error(
                span,
                format!("duplicate local '{name}' in this scope"),
            ));
        }
        if matches!(value.kind, ast::ExprKind::RangeIndex { .. }) {
            return self.declare_slice(name, exclusive, value, annotation, span);
        }
        let ast::ExprKind::Var(owner) = &value.kind else {
            return Err(error(
                value.span,
                "can only borrow a whole owned local, not an element, temporary, or reborrow",
            ));
        };
        let id = self.lookup_at(owner, value.span)?;
        if matches!(self.f.locals[id].ty, Ty::Ref { .. }) {
            return Err(error(
                value.span,
                "shared reference parameter cannot be reborrowed",
            ));
        }
        if exclusive
            && (matches!(self.f.locals[id].ty, Ty::Record { .. })
                || self.f.locals[id].ty.owned_record_array_layout().is_some())
        {
            return Err(error(
                value.span,
                "exclusive record references are not supported",
            ));
        }
        if matches!(self.f.locals[id].ty, Ty::Enum { .. } | Ty::Sum { .. }) {
            return Err(error(value.span, "enum references are not supported"));
        }
        if exclusive && !self.f.locals[id].mutable {
            return Err(error(
                value.span,
                format!("cannot exclusively borrow immutable '{owner}'"),
            ));
        }
        self.direct_access(id, exclusive, value.span)?;
        if let Some(t) = annotation {
            let ast::Type::Ref { mutable, inner } = t else {
                return Err(error(span, "loan requires a reference type annotation"));
            };
            if *mutable != exclusive {
                return Err(error(
                    span,
                    "loan mutability differs from its declared type",
                ));
            }
            needs(
                &self.f.locals[id].ty,
                &ty(inner, span, self.nominals)?,
                span,
            )?;
        }
        self.scopes.last_mut().unwrap().insert(
            name.to_owned(),
            Binding::Loan {
                target: id,
                exclusive,
            },
        );
        Ok(())
    }
    pub(super) fn loan_target(&self, reference: &ast::Expr, write: bool) -> R<LocalId> {
        let ast::ExprKind::Var(name) = &reference.kind else {
            return Err(error(
                reference.span,
                "dereference requires a lexical loan name",
            ));
        };
        match self.binding(name) {
            Some(Binding::ExclusiveOwnedRef { target, .. }) => {
                self.transient_access(target, write, reference.span)?;
                Ok(target)
            }
            Some(Binding::SnapshotRef(id)) if !write => Ok(id),
            Some(Binding::SnapshotRef(_)) => Err(error(
                reference.span,
                "cannot write through a shared record reference",
            )),
            Some(Binding::Loan { target, exclusive }) if !write || exclusive => {
                self.transient_access(target, write, reference.span)?;
                Ok(target)
            }
            Some(Binding::Loan { .. }) => {
                Err(error(reference.span, "cannot write through a shared loan"))
            }
            Some(Binding::Value(id)) if self.f.locals[id].ty.borrowed_slice().is_some() => {
                let (_, mutable) = self.f.locals[id]
                    .ty
                    .borrowed_slice()
                    .expect("checked slice reference");
                Err(error(
                    reference.span,
                    if mutable {
                        "whole-reference assignment is not supported"
                    } else {
                        "cannot write through a shared slice parameter"
                    },
                ))
            }
            Some(Binding::Value(id)) if self.f.locals[id].ty.borrowed_array().is_some() => {
                let (_, _, mutable) = self.f.locals[id]
                    .ty
                    .borrowed_array()
                    .expect("checked reference");
                Err(error(
                    reference.span,
                    if mutable {
                        "whole-reference assignment is not supported"
                    } else {
                        "cannot write through a shared reference parameter"
                    },
                ))
            }
            _ => Err(error(
                reference.span,
                format!("'{name}' is not a lexical loan"),
            )),
        }
    }
}

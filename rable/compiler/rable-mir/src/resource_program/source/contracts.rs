//! Typed ghost expressions for ordinary resource contracts. Ownership
//! provenance clauses are resolved to signature facts, never executable
//! comparisons of allocation identity.
use super::*;

struct Lower<'a> {
    sig: &'a Signature,
    post: bool,
    binders: BTreeMap<String, usize>,
    next_binder: usize,
    steps: usize,
}
impl<'a> Lower<'a> {
    fn new(sig: &'a Signature, post: bool) -> Self {
        Self {
            sig,
            post,
            binders: BTreeMap::new(),
            next_binder: 0,
            steps: 0,
        }
    }
    fn param(&self, name: &str, span: Span) -> R<ResourceParam> {
        let id = self
            .sig
            .names
            .get(name)
            .ok_or_else(|| error(span, "contract must refer to a formal parameter"))?;
        Ok(self.sig.params[*id])
    }
    fn scalar_param(&self, name: &str, span: Span) -> R<(LocalId, ScalarType)> {
        let p = self.param(name, span)?;
        let ParamMode::Scalar(t) = p.mode else {
            return Err(error(span, "resource formal requires a snapshot query"));
        };
        Ok((p.local, t))
    }
    fn snapshot(&self, e: &Expr) -> R<Snapshot> {
        let snapshot = match &e.kind {
            ExprKind::Var(name) => {
                let p = self.param(name, e.span)?;
                need(
                    match p.mode {
                        ParamMode::Take => !self.post,
                        ParamMode::Share | ParamMode::Mut => true,
                        _ => false,
                    },
                    e.span,
                    "current snapshot requires entry owner or live borrowed parameter",
                )?;
                Snapshot::Current(p.local)
            }
            ExprKind::Old(value) => {
                need(self.post, e.span, "old snapshot only in ensures")?;
                let ExprKind::Var(name) = &value.kind else {
                    return Err(error(
                        e.span,
                        "old resource snapshot must identify formal parameter",
                    ));
                };
                let p = self.param(name, value.span)?;
                need(
                    !matches!(p.mode, ParamMode::Scalar(_)),
                    e.span,
                    "expected old resource, not scalar",
                )?;
                Snapshot::Old(p.local)
            }
            ExprKind::Result => {
                need(
                    self.post && self.sig.result == ResultMode::Owner,
                    e.span,
                    "owned result snapshot only in owned ensures",
                )?;
                Snapshot::Result
            }
            _ => {
                return Err(error(
                    e.span,
                    "expected current/old resource formal or owned result snapshot",
                ));
            }
        };
        Ok(snapshot)
    }
    fn hint(&self, e: &Expr, depth: usize) -> R<Option<ScalarType>> {
        need(depth <= 64, e.span, "resource contract nesting limit")?;
        use ScalarType::*;
        Ok(match &e.kind {
            ExprKind::Int(_) => None,
            ExprKind::Bool(_) => Some(Bool),
            ExprKind::Var(name) => Some(if self.binders.contains_key(name) {
                U64
            } else {
                self.scalar_param(name, e.span)?.1
            }),
            ExprKind::Old(value) => {
                let ExprKind::Var(name) = &value.kind else {
                    return Err(error(e.span, "old scalar needs parameter name"));
                };
                Some(self.scalar_param(name, e.span)?.1)
            }
            ExprKind::Result => {
                let ResultMode::Scalar(t) = self.sig.result else {
                    return Err(error(e.span, "expected scalar result"));
                };
                Some(t)
            }
            ExprKind::Call(name, _) if matches!(name.as_str(), "proof_len" | "proof_cap") => {
                Some(U64)
            }
            ExprKind::Call(name, _) if name == "proof_at" => Some(U8),
            ExprKind::Binary(op, l, r) => {
                if matches!(op, BinOp::Add | BinOp::Sub) {
                    self.hint(l, depth + 1)?.or(self.hint(r, depth + 1)?)
                } else {
                    Some(Bool)
                }
            }
            ExprKind::Unary(UnOp::Not, _) | ExprKind::Quantifier { .. } => Some(Bool),
            _ => return Err(error(e.span, "unsupported resource contract expression")),
        })
    }
    fn expr(&mut self, e: &Expr, ty: ScalarType, depth: usize) -> R<ContractExpr> {
        self.steps += 1;
        need(
            self.steps <= MAX_OPS && depth <= 64,
            e.span,
            "resource contract work/nesting limit",
        )?;
        use ContractKind as K;
        use ScalarType as T;
        let kind = match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => match literal(e, ty)? {
                Operand::U8(v) => K::U8(v),
                Operand::U64(v) => K::U64(v),
                Operand::Bool(v) => K::Bool(v),
                Operand::Local(_) => unreachable!(),
            },
            ExprKind::Var(name) => {
                if let Some(id) = self.binders.get(name).copied() {
                    need(ty == T::U64, e.span, "quantifier binder requires u64")?;
                    K::Binder(id)
                } else {
                    let (id, t) = self.scalar_param(name, e.span)?;
                    need(ty == t, e.span, "wrong scalar parameter type in contract")?;
                    K::Scalar(id)
                }
            }
            ExprKind::Old(value) => {
                need(self.post, e.span, "old only in ensures")?;
                let ExprKind::Var(name) = &value.kind else {
                    return Err(error(e.span, "old scalar requires formal parameter"));
                };
                need(
                    !self.binders.contains_key(name),
                    e.span,
                    "quantifier binder has no entry snapshot",
                )?;
                let (id, t) = self.scalar_param(name, e.span)?;
                need(ty == t, e.span, "old scalar type mismatch")?;
                K::OldScalar(id)
            }
            ExprKind::Result => {
                need(
                    self.post && self.sig.result == ResultMode::Scalar(ty),
                    e.span,
                    "result scalar not available in this contract",
                )?;
                K::ResultScalar
            }
            ExprKind::Call(name, args) => match (name.as_str(), args.as_slice(), ty) {
                ("proof_len", [owner], T::U64) => K::Len(self.snapshot(owner)?),
                ("proof_cap", [owner], T::U64) => K::Cap(self.snapshot(owner)?),
                ("proof_at", [owner, index], T::U8) => K::At {
                    owner: self.snapshot(owner)?,
                    index: Box::new(self.expr(index, T::U64, depth + 1)?),
                },
                _ => {
                    return Err(error(
                        e.span,
                        "unsupported ghost query or wrong argument/result type",
                    ));
                }
            },
            ExprKind::Binary(op, left, right) => {
                let operand = op_arg_type(
                    *op,
                    self.hint(left, depth + 1)?,
                    self.hint(right, depth + 1)?,
                    Some(ty),
                    e.span,
                )?;
                let left = Box::new(self.expr(left, operand, depth + 1)?);
                let right = Box::new(self.expr(right, operand, depth + 1)?);
                K::Binary {
                    op: *op,
                    left,
                    right,
                }
            }
            ExprKind::Unary(UnOp::Not, value) => {
                need(ty == T::Bool, e.span, "logical not requires bool")?;
                K::Not(Box::new(self.expr(value, T::Bool, depth + 1)?))
            }
            ExprKind::Quantifier {
                universal,
                name,
                ty: binder_ty,
                lower,
                upper,
                body,
            } => {
                need(
                    *universal
                        && *binder_ty == Type::U64
                        && ty == T::Bool
                        && !self.binders.contains_key(name)
                        && !self.sig.names.contains_key(name),
                    e.span,
                    "resource contract supports only fresh bounded forall u64 binders",
                )?;
                let lo = Box::new(self.expr(lower, T::U64, depth + 1)?);
                let hi = Box::new(self.expr(upper, T::U64, depth + 1)?);
                let binder = self.next_binder;
                self.next_binder += 1;
                self.binders.insert(name.clone(), binder);
                let body = Box::new(self.expr(body, T::Bool, depth + 1)?);
                self.binders.remove(name);
                K::Forall {
                    binder,
                    lo,
                    hi,
                    body,
                }
            }
            _ => return Err(error(e.span, "unsupported resource contract expression")),
        };
        Ok(ContractExpr { ty, kind })
    }
}
fn provenance(e: &Expr, sig: &Signature) -> R<Option<ReturnOrigin>> {
    let ExprKind::Call(name, args) = &e.kind else {
        return Ok(None);
    };
    let origin = match name.as_str() {
        "proof_fresh_owner" => {
            need(
                matches!(args.as_slice(),[r] if r.kind==ExprKind::Result),
                e.span,
                "fresh provenance requires exact owned result",
            )?;
            ReturnOrigin::Fresh
        }
        "proof_same_owner" => {
            let [result, old] = args.as_slice() else {
                return Err(error(
                    e.span,
                    "transfer provenance takes result and old taken formal",
                ));
            };
            need(
                result.kind == ExprKind::Result,
                e.span,
                "transfer provenance requires exact owned result",
            )?;
            let ExprKind::Old(value) = &old.kind else {
                return Err(error(e.span, "transfer provenance needs old taken formal"));
            };
            let ExprKind::Var(name) = &value.kind else {
                return Err(error(e.span, "expected formal name in old snapshot"));
            };
            let id = *sig
                .names
                .get(name)
                .ok_or_else(|| error(e.span, "unknown transfer provenance formal"))?;
            need(
                sig.params[id].mode == ParamMode::Take,
                e.span,
                "transfer provenance must identify a taken owner",
            )?;
            ReturnOrigin::TransferParam(id)
        }
        _ => return Ok(None),
    };
    need(
        sig.result == ResultMode::Owner,
        e.span,
        "owner provenance only allowed for owned result",
    )?;
    Ok(Some(origin))
}
pub(super) fn lower_contracts(
    f: &ast::Function,
    sig: &Signature,
) -> R<(Vec<ContractExpr>, Vec<ContractExpr>, Option<ReturnOrigin>)> {
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut origin = None;
    let mut before = Lower::new(sig, false);
    for e in &f.requires {
        requires.push(before.expr(e, ScalarType::Bool, 0)?);
    }
    let mut after = Lower::new(sig, true);
    for e in &f.ensures {
        if let Some(o) = provenance(e, sig)? {
            need(
                origin.replace(o).is_none(),
                e.span,
                "exactly one owner return provenance clause",
            )?;
        } else {
            ensures.push(after.expr(e, ScalarType::Bool, 0)?);
        }
    }
    need(
        (sig.result == ResultMode::Owner) == origin.is_some(),
        f.span,
        "owned result requires exactly one Fresh or TransferParam provenance clause",
    )?;
    Ok((requires, ensures, origin))
}

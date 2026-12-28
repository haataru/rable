//! Strict source boundary for the finite, closed owned-sequence proof.
//! Reuses ordinary concrete record/const specialization and value shape
//! resolution; never lowers to the byte-owner or pure MIR profile.
use super::*;
use crate::owned_sequence as seq;
use ast::{ExprKind as E, StmtKind as S, Type};

mod owner_contract;

fn need(ok: bool, span: Span, message: &str) -> R<()> {
    if ok {
        Ok(())
    } else {
        Err(error(span, message))
    }
}
fn reserved(name: &str) -> bool {
    matches!(
        name,
        "Vec"
            | "Option"
            | "vec_try_pop"
            | "vec_try_replace"
            | "vec_empty"
            | "vec_try_reserve"
            | "vec_try_push"
            | "vec_len"
            | "vec_at"
            | "vec_drop"
            | "String"
            | "Result"
            | "string_try_from_utf8"
            | "string_into_bytes"
            | "string_byte_len"
            | "string_try_append"
            | "string_byte_at"
            | "string_drop"
    )
}

fn module_reserved(name: &str) -> bool {
    reserved(name)
        || matches!(
            name,
            "proof_same_owner"
                | "proof_fresh_owner"
                | "proof_cap"
                | "proof_prefix"
                | "proof_append"
        )
}
fn signature(program: &ast::Program) -> R<&ast::Function> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    need(
        program.functions.len() == 1 && program.enums.is_empty(),
        span,
        "owned sequence requires one standalone main and no enum declarations",
    )?;
    let f = &program.functions[0];
    need(
        f.name == "main"
            && f.verified
            && !f.total
            && !f.is_generic()
            && f.params.is_empty()
            && f.decreases.is_none()
            && f.effects == [ast::Effect::Alloc],
        f.span,
        "owned sequence requires #[verified] parameterless non-generic main, no totality, exactly effects [Alloc]",
    )?;
    contract_shape(f, false)?;
    reserved_declarations(program, reserved)?;
    Ok(f)
}

fn owner_type(t: &Type) -> bool {
    matches!(t, Type::Named(name, _) if name == "Vec" || name == "String")
}

fn contract_shape(f: &ast::Function, owner: bool) -> R<()> {
    need(
        matches!(
            f.requires.as_slice(),
            [] | [ast::Expr {
                kind: E::Bool(true),
                ..
            }]
        ) && f.ensures.len() == if owner { 2 } else { 1 },
        f.span,
        if owner {
            "owned sequence owner result requires no precondition (or literal true) and exactly two ensures: identity and complete state"
        } else {
            "owned sequence requires no precondition (or literal true) and one explicit ensures"
        },
    )
}

fn reserved_declarations(program: &ast::Program, reserved: fn(&str) -> bool) -> R<()> {
    for item in &program.structs {
        need(
            !reserved(&item.name),
            item.span,
            "reserved owned sequence nominal name",
        )?;
    }
    for item in &program.constants {
        need(
            !reserved(&item.name),
            item.span,
            "reserved owned sequence constant name",
        )?;
    }
    Ok(())
}
fn copy_type(t: &Type, span: Span, nominals: &Nominals) -> R<Ty> {
    let ty = records::closed_owned_value_type(t, nominals).ok_or_else(|| {
        error(
            span,
            "expected exact concrete closed scalar, record, or bounded array value type",
        )
    })?;
    seq::shape(&ty)
        .map_err(|issue| error(span, format!("owned sequence element shape: {issue:?}")))?;
    Ok(ty)
}
type SourceResult = (seq::SequenceProgram, Vec<Option<seq::Value>>);
/// Canonical complete copy literal by its already resolved exact type.
/// No arbitrary expressions or partially constructed aggregate operands.
fn literal(
    ty: &Ty,
    e: &ast::Expr,
    nominals: &Nominals,
    work: &mut usize,
    depth: usize,
) -> R<seq::Value> {
    *work = work
        .checked_sub(1)
        .ok_or_else(|| error(e.span, "owned sequence literal work limit"))?;
    need(depth <= 64, e.span, "owned sequence literal nesting limit")?;
    use seq::Value as V;
    let value = match (&e.kind, ty) {
        (E::Bool(b), Ty::Bool) => V::Bool(*b),
        (E::ConstValue { ty: source, value }, _) => {
            constants::validated(source, *value, e.span)?;
            need(
                calls::scalar(source).as_ref() == Some(ty),
                e.span,
                "constant has different exact type",
            )?;
            match value {
                ast::ConstScalar::Bool(b) => V::Bool(*b),
                ast::ConstScalar::Int(n) => integer(ty, *n, e.span)?,
            }
        }
        (E::Int(n), _) => integer(ty, *n, e.span)?,
        (E::Unary(ast::UnOp::Neg, x), _) => {
            need(
                ty.is_signed_integer(),
                e.span,
                "negative literal needs a signed integer type",
            )?;
            let E::Int(n) = x.kind else {
                return Err(error(
                    e.span,
                    "only signed integer literal negation is supported",
                ));
            };
            let n = n
                .checked_neg()
                .ok_or_else(|| error(e.span, "signed literal overflow"))?;
            integer(ty, n, e.span)?
        }
        (
            E::Record {
                name,
                type_args,
                fields,
            },
            Ty::Record {
                name: expected,
                fields: declared,
            },
        ) => {
            need(
                type_args.is_empty() && name == expected && nominals.get(name) == Some(ty),
                e.span,
                "record literal has wrong exact concrete nominal type",
            )?;
            let mut out = vec![None; declared.len()];
            for (index, field_ty, expr) in records::record_initializers(ty, fields, e.span)? {
                out[index] = Some(literal(field_ty, expr, nominals, work, depth + 1)?);
            }
            let fields = out
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| error(e.span, "missing record initializer"))?;
            V::Record {
                name: name.clone(),
                fields,
            }
        }
        (E::Array(items), Ty::Array(elem, n)) => {
            need(
                items.len() == *n,
                e.span,
                "array literal extent differs from exact type",
            )?;
            V::Array(
                items
                    .iter()
                    .map(|x| literal(elem, x, nominals, work, depth + 1))
                    .collect::<R<_>>()?,
            )
        }
        _ => {
            return Err(error(
                e.span,
                "expected complete owned sequence literal (not a computation or partial initializer)",
            ));
        }
    };
    Ok(value)
}
fn integer(ty: &Ty, n: i128, span: Span) -> R<seq::Value> {
    use seq::Value as V;
    let invalid = || error(span, "integer literal outside exact declared type");
    let (lo, hi) = ty.integer_bounds().ok_or_else(invalid)?;
    need(
        lo <= n && n <= hi,
        span,
        "integer literal outside exact declared type",
    )?;
    // The checked width is explicit before converting to the matching
    // scalar variant. No implicit cast or common integer type.
    Ok(match ty {
        Ty::I8 => V::I8(i8::try_from(n).map_err(|_| invalid())?),
        Ty::I16 => V::I16(i16::try_from(n).map_err(|_| invalid())?),
        Ty::I32 => V::I32(i32::try_from(n).map_err(|_| invalid())?),
        Ty::I64 => V::I64(i64::try_from(n).map_err(|_| invalid())?),
        Ty::U8 => V::U8(u8::try_from(n).map_err(|_| invalid())?),
        Ty::U16 => V::U16(u16::try_from(n).map_err(|_| invalid())?),
        Ty::U32 => V::U32(u32::try_from(n).map_err(|_| invalid())?),
        Ty::U64 => V::U64(u64::try_from(n).map_err(|_| invalid())?),
        _ => return Err(invalid()),
    })
}
fn checked_literal(ty: &Ty, e: &ast::Expr, nominals: &Nominals, work: &mut usize) -> R<seq::Value> {
    let value = literal(ty, e, nominals, work, 0)?;
    seq::validate_value(ty, &value)
        .map_err(|issue| error(e.span, format!("owned sequence literal shape: {issue:?}")))?;
    Ok(value)
}
struct RelationWalker<'a> {
    ty: &'a Ty,
    nominals: &'a Nominals,
    params: &'a BTreeMap<&'a str, (LocalId, &'a Ty)>,
    work: &'a mut usize,
    out: Vec<seq::ReturnAlternative>,
}

impl RelationWalker<'_> {
    fn walk(&mut self, e: &ast::Expr, depth: usize) -> R<()> {
        *self.work = self
            .work
            .checked_sub(1)
            .ok_or_else(|| error(e.span, "owned sequence contract work limit"))?;
        need(
            depth <= 64,
            e.span,
            "owned sequence result clause nesting limit",
        )?;
        match &e.kind {
            E::Binary(BinOp::Or, a, b) => {
                self.walk(a, depth + 1)?;
                self.walk(b, depth + 1)
            }
            E::Binary(BinOp::Eq, l, r) if l.kind == E::Result => {
                need(
                    self.out.len() < seq::MAX_RETURNS,
                    e.span,
                    "owned sequence allowed result limit",
                )?;
                let alternative = if let E::Var(name) = &r.kind
                    && let Some(&(id, ty)) = self.params.get(name.as_str())
                {
                    need(
                        ty == self.ty,
                        r.span,
                        "result parameter must have exact result type",
                    )?;
                    seq::ReturnAlternative::Param(id)
                } else {
                    seq::ReturnAlternative::Literal(checked_literal(
                        self.ty,
                        r,
                        self.nominals,
                        self.work,
                    )?)
                };
                self.out.push(alternative);
                Ok(())
            }
            _ => Err(error(
                e.span,
                "owned sequence ensures requires result == complete literal or immutable parameter, or a disjunction of those equalities",
            )),
        }
    }
}

fn return_relation(
    f: &ast::Function,
    result: Option<&Ty>,
    params: &BTreeMap<&str, (LocalId, &Ty)>,
    nominals: &Nominals,
    work: &mut usize,
) -> R<seq::ReturnRelation> {
    let clause = &f.ensures[0];
    let Some(ty) = result else {
        need(
            clause.kind == E::Bool(true),
            clause.span,
            "unit owned sequence requires ensures {true}",
        )?;
        return Ok(seq::ReturnRelation::Unit);
    };
    let mut walker = RelationWalker {
        ty,
        nominals,
        params,
        work,
        out: vec![],
    };
    walker.walk(clause, 0)?;
    Ok(seq::ReturnRelation::Copy(walker.out))
}

fn allowed_returns(
    f: &ast::Function,
    result: Option<&Ty>,
    nominals: &Nominals,
    work: &mut usize,
) -> R<Vec<Option<seq::Value>>> {
    match return_relation(f, result, &BTreeMap::new(), nominals, work)? {
        seq::ReturnRelation::Unit => Ok(vec![None]),
        seq::ReturnRelation::Copy(alternatives) => alternatives
            .into_iter()
            .map(|alt| match alt {
                seq::ReturnAlternative::Literal(value) => Ok(Some(value)),
                seq::ReturnAlternative::Param(_) => Err(error(
                    f.span,
                    "closed single function has no return parameter",
                )),
            })
            .collect(),
        seq::ReturnRelation::Owner(_) => {
            Err(error(f.span, "closed copy result cannot return an owner"))
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct LocalBinding {
    id: LocalId,
    kind: seq::LocalKind,
    mutable: bool,
    available: bool,
}
#[derive(Default)]
struct Draft {
    ops: Vec<seq::Op>,
    spans: Vec<Span>,
    exit: Option<(seq::Exit, Span)>,
}
struct ScopedArm<'a> {
    block: BlockId,
    body: &'a [ast::Stmt],
    binding: Option<(&'a str, LocalBinding)>,
}
#[derive(Clone, Debug)]
struct CallSignature {
    callee: seq::FunctionId,
    params: Vec<seq::LocalKind>,
    result: seq::FunctionResult,
}

struct SourceBuilder<'a> {
    nominals: &'a Nominals,
    calls: Option<&'a BTreeMap<&'a str, CallSignature>>,
    shapes: Vec<Ty>,
    locals: Vec<seq::LocalDecl>,
    scopes: Vec<BTreeMap<String, LocalBinding>>,
    blocks: Vec<Draft>,
    at: Option<BlockId>,
    result: seq::FunctionResult,
    work: usize,
    ops: usize,
}
impl<'a> SourceBuilder<'a> {
    fn new(nominals: &'a Nominals) -> Self {
        Self {
            nominals,
            calls: None,
            shapes: vec![],
            locals: vec![],
            scopes: vec![BTreeMap::new()],
            blocks: vec![Draft::default()],
            at: Some(0),
            result: seq::FunctionResult::Unit,
            work: seq::MAX_WORK,
            ops: 0,
        }
    }
    fn charge(&mut self, span: Span) -> R<()> {
        self.work = self
            .work
            .checked_sub(1)
            .ok_or_else(|| error(span, "owned sequence source work limit"))?;
        need(
            self.scopes.len() <= 64,
            span,
            "owned sequence source scope limit",
        )
    }
    fn intern(&mut self, ty: Ty, span: Span) -> R<seq::ShapeId> {
        seq::shape(&ty)
            .map_err(|issue| error(span, format!("owned sequence element shape: {issue:?}")))?;
        if let Some(id) = self.shapes.iter().position(|t| *t == ty) {
            return Ok(id);
        }
        need(
            self.shapes.len() < seq::MAX_SHAPES,
            span,
            "owned sequence shape limit",
        )?;
        let id = self.shapes.len();
        self.shapes.push(ty);
        Ok(id)
    }
    fn copy_shape(&mut self, t: &Type, span: Span) -> R<seq::ShapeId> {
        self.intern(copy_type(t, span, self.nominals)?, span)
    }
    fn local_kind(&mut self, t: &Type, span: Span) -> R<seq::LocalKind> {
        if let Type::Named(name, args) = t
            && name == "Vec"
        {
            let [element] = args.as_slice() else {
                return Err(error(span, "Vec requires one concrete element type"));
            };
            return Ok(seq::LocalKind::Owner(seq::OwnerType::vector(
                self.copy_shape(element, span)?,
            )));
        }
        if matches!(t, Type::Named(name, args) if name == "String" && args.is_empty()) {
            return Ok(seq::LocalKind::Owner(seq::OwnerType::text(
                self.intern(Ty::U8, span)?,
            )));
        }
        Ok(seq::LocalKind::Value(self.copy_shape(t, span)?))
    }
    fn param_kind(&mut self, t: &Type, span: Span) -> R<seq::LocalKind> {
        if let Type::Ref { mutable, inner } = t {
            let Type::Named(name, args) = inner.as_ref() else {
                return Err(error(
                    span,
                    "loan formal requires exactly &Vec<T> or &mut Vec<T>",
                ));
            };
            let [element] = args.as_slice() else {
                return Err(error(span, "loan formal requires one concrete Vec element"));
            };
            need(name == "Vec", span, "loan formal requires a whole Vec")?;
            let shape = self.copy_shape(element, span)?;
            return Ok(if *mutable {
                seq::LocalKind::Exclusive(shape)
            } else {
                seq::LocalKind::Shared(shape)
            });
        }
        self.local_kind(t, span)
    }
    fn slot(&mut self, kind: seq::LocalKind, mutable: bool, span: Span) -> R<LocalId> {
        need(
            self.locals.len() < seq::MAX_LOCALS,
            span,
            "owned sequence local limit",
        )?;
        let id = self.locals.len();
        self.locals.push(seq::LocalDecl { kind, mutable });
        Ok(id)
    }
    fn block(&mut self, span: Span) -> R<BlockId> {
        need(
            self.blocks.len() < seq::MAX_BLOCKS,
            span,
            "owned sequence block limit",
        )?;
        let id = self.blocks.len();
        self.blocks.push(Draft::default());
        Ok(id)
    }
    fn emit(&mut self, op: seq::Op, span: Span) -> R<()> {
        need(
            self.ops < seq::MAX_OPS,
            span,
            "owned sequence operation limit",
        )?;
        self.ops += 1;
        let b = &mut self.blocks[self.at.expect("active source block")];
        b.ops.push(op);
        b.spans.push(span);
        Ok(())
    }
    fn finish(&mut self, exit: seq::Exit, span: Span) {
        self.blocks[self.at.take().expect("active source block")].exit = Some((exit, span));
    }
    fn binding(&self, name: &str, span: Span) -> R<LocalBinding> {
        let b = self
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name))
            .copied()
            .ok_or_else(|| error(span, format!("unknown owned sequence local '{name}'")))?;
        need(b.available, span, "use after move or drop of owner")?;
        Ok(b)
    }
    fn direct(&self, e: &ast::Expr) -> R<LocalBinding> {
        let E::Var(name) = &e.kind else {
            return Err(error(e.span, "expected direct local"));
        };
        self.binding(name, e.span)
    }
    fn consume(&mut self, e: &ast::Expr) -> R<(LocalId, seq::OwnerType)> {
        let b = self.direct(e)?;
        let seq::LocalKind::Owner(shape) = b.kind else {
            return Err(error(
                e.span,
                "expected owning sequence, not copy value or loan",
            ));
        };
        let E::Var(name) = &e.kind else {
            unreachable!()
        };
        self.scopes
            .iter_mut()
            .rev()
            .find_map(|s| s.get_mut(name))
            .expect("resolved binding")
            .available = false;
        Ok((b.id, shape))
    }
    fn borrow_owner(&self, e: &ast::Expr, mutate: bool) -> R<(LocalId, seq::ShapeId)> {
        let E::Borrow { mutable, expr } = &e.kind else {
            return Err(error(
                e.span,
                "primitive requires explicit whole-owner borrow",
            ));
        };
        let b = self.direct(expr)?;
        let seq::LocalKind::Owner(shape) = b.kind else {
            return Err(error(e.span, "borrow must identify an owned Vec"));
        };
        need(
            *mutable == mutate && (!mutate || b.mutable),
            e.span,
            "wrong borrow mode or immutable owner",
        )?;
        need(
            shape.flavor == seq::OwnerFlavor::Vector,
            e.span,
            "Vec primitive or loan cannot use String",
        )?;
        Ok((b.id, shape.shape))
    }
    fn borrow_text(&self, e: &ast::Expr) -> R<LocalId> {
        self.borrow_text_mode(e, false)
    }
    fn borrow_text_mode(&self, e: &ast::Expr, write: bool) -> R<LocalId> {
        let E::Borrow { mutable, expr } = &e.kind else {
            return Err(error(
                e.span,
                "text primitive requires direct String borrow",
            ));
        };
        need(
            *mutable == write,
            e.span,
            "text borrow mutability does not match operation",
        )?;
        let b = self.direct(expr)?;
        let Some(owner) = b.kind.owner_type() else {
            return Err(error(e.span, "expected direct String owner"));
        };
        need(
            owner.flavor == seq::OwnerFlavor::Utf8Text,
            e.span,
            "expected String, not raw Vec",
        )?;
        need(
            !write || b.mutable,
            e.span,
            "String destination must be mutable",
        )?;
        Ok(b.id)
    }
    /// Loan formals are already scoped references. They are used directly,
    /// never reborrowed. Only the four admitted storage primitives call
    /// this helper; pop/replace and call packets use owner-only borrowing.
    fn storage(&self, e: &ast::Expr, mutate: bool) -> R<(LocalId, seq::ShapeId)> {
        if matches!(e.kind, E::Var(_)) {
            let b = self.direct(e)?;
            let Some((mode, shape)) = b.kind.loan() else {
                return Err(error(
                    e.span,
                    "owned Vec primitive requires explicit borrow",
                ));
            };
            need(
                !mutate || mode == seq::LoanMode::Exclusive,
                e.span,
                "shared loan cannot mutate storage",
            )?;
            return Ok((b.id, shape));
        }
        self.borrow_owner(e, mutate)
    }
    fn operand(&mut self, e: &ast::Expr, shape: seq::ShapeId) -> R<seq::Operand> {
        self.charge(e.span)?;
        if let E::Var(name) = &e.kind {
            let b = self.binding(name, e.span)?;
            need(
                b.kind == seq::LocalKind::Value(shape),
                e.span,
                "expected copy value of exact element type (not an owner)",
            )?;
            Ok(seq::Operand::Local(b.id))
        } else if let E::Field(base, name) = &e.kind {
            // Complete one ordinary by-value field read now, before the
            // surrounding call/primitive or assignment consumes operands.
            self.charge(base.span)?;
            let source = self.direct(base)?;
            let seq::LocalKind::Value(source_shape) = source.kind else {
                return Err(error(
                    base.span,
                    "projection requires initialized copy record local, not an owner",
                ));
            };
            let source_ty = &self.shapes[source_shape];
            need(
                matches!(source_ty, Ty::Record { .. }),
                base.span,
                "projection requires initialized copy record local",
            )?;
            let (field, field_ty) = records::record_field(source_ty, name)
                .ok_or_else(|| error(e.span, format!("unknown field '{name}'")))?;
            need(
                *field_ty == self.shapes[shape],
                e.span,
                "projected field must match exact copy value type",
            )?;
            let dest = self.slot(seq::LocalKind::Value(shape), false, e.span)?;
            self.emit(
                seq::Op::Project {
                    source: source.id,
                    field,
                    dest,
                },
                e.span,
            )?;
            Ok(seq::Operand::Local(dest))
        } else {
            let value = checked_literal(&self.shapes[shape], e, self.nominals, &mut self.work)?;
            Ok(seq::Operand::Literal { shape, value })
        }
    }
    fn helper_call(
        &mut self,
        name: &str,
        args: &[ast::Expr],
        dest: seq::CallDest,
        span: Span,
    ) -> R<()> {
        let sig = self
            .calls
            .and_then(|table| table.get(name))
            .ok_or_else(|| error(span, "unknown or unsupported owned sequence helper"))?;
        need(
            name != "main",
            span,
            "cannot call the owned sequence entry function",
        )?;
        need(
            args.len() == sig.params.len(),
            span,
            "helper argument count mismatch",
        )?;
        let result = match dest {
            seq::CallDest::Unit => seq::FunctionResult::Unit,
            seq::CallDest::Copy(id) => {
                let seq::LocalKind::Value(shape) = self.locals[id].kind else {
                    return Err(error(span, "helper copy destination must be a copy local"));
                };
                seq::FunctionResult::Copy(shape)
            }
            seq::CallDest::Owner(id) => {
                let seq::LocalKind::Owner(shape) = self.locals[id].kind else {
                    return Err(error(
                        span,
                        "helper owner destination must be a fresh owner local",
                    ));
                };
                seq::FunctionResult::Owner(shape)
            }
        };
        need(
            result == sig.result,
            span,
            "helper result must match exact copy destination, owner destination or unit",
        )?;
        let callee = sig.callee;
        let mut operands = Vec::with_capacity(args.len());
        let mut resources = BTreeSet::new();
        let mut takes = Vec::new();
        // Validate the entire packet before consuming any owning binding.
        // Borrowing a local is not a source-level move; its owner remains
        // available after this synchronous call, never as another actual
        // in the same packet.
        for (arg, kind) in args.iter().zip(&sig.params) {
            let actual = match kind {
                seq::LocalKind::Value(shape) => seq::CallArg::Copy(self.operand(arg, *shape)?),
                seq::LocalKind::Owner(shape) => {
                    let b = self.direct(arg)?;
                    need(
                        b.kind == seq::LocalKind::Owner(*shape),
                        arg.span,
                        "taken owner must have exact shape and owner flavor",
                    )?;
                    need(
                        resources.insert(b.id),
                        arg.span,
                        "call resource actuals must be distinct",
                    )?;
                    takes.push(arg);
                    seq::CallArg::Take(b.id)
                }
                seq::LocalKind::Shared(shape) | seq::LocalKind::Exclusive(shape) => {
                    let exclusive = matches!(kind, seq::LocalKind::Exclusive(_));
                    let (owner, element) = self.borrow_owner(arg, exclusive)?;
                    need(
                        element == *shape,
                        arg.span,
                        "lent owner must have exact Vec element type",
                    )?;
                    need(
                        resources.insert(owner),
                        arg.span,
                        "call resource actuals must be distinct",
                    )?;
                    if exclusive {
                        seq::CallArg::Mut(owner)
                    } else {
                        seq::CallArg::Share(owner)
                    }
                }
            };
            operands.push(actual);
        }
        if let seq::CallDest::Owner(id) = dest {
            need(
                !resources.contains(&id),
                span,
                "owner result destination aliases call resource",
            )?;
        }
        for arg in takes {
            self.consume(arg)?;
        }
        self.emit(
            seq::Op::Call {
                callee,
                args: operands,
                dest,
            },
            span,
        )
    }

    fn copy_rhs(&mut self, dest: LocalId, shape: seq::ShapeId, e: &ast::Expr) -> R<()> {
        if let E::Call(name, args) = &e.kind {
            let op = match (name.as_str(), args.as_slice()) {
                ("vec_try_reserve", [owner, target]) => {
                    need(
                        self.shapes[shape] == Ty::Bool,
                        e.span,
                        "reserve returns bool",
                    )?;
                    let (owner, _) = self.storage(owner, true)?;
                    let u64_shape = self.intern(Ty::U64, e.span)?;
                    seq::Op::ReserveTo {
                        owner,
                        target: self.operand(target, u64_shape)?,
                        success: dest,
                    }
                }
                ("vec_try_push", [owner, value]) => {
                    need(self.shapes[shape] == Ty::Bool, e.span, "push returns bool")?;
                    let (owner, element) = self.storage(owner, true)?;
                    seq::Op::Push {
                        owner,
                        value: self.operand(value, element)?,
                        success: dest,
                    }
                }
                ("string_byte_len", [owner]) => {
                    need(
                        self.shapes[shape] == Ty::U64,
                        e.span,
                        "string_byte_len returns u64",
                    )?;
                    seq::Op::TextLen {
                        owner: self.borrow_text(owner)?,
                        dest,
                    }
                }
                ("string_byte_at", [owner, index]) => {
                    need(
                        self.shapes[shape] == Ty::U8,
                        e.span,
                        "string_byte_at returns u8",
                    )?;
                    let owner = self.borrow_text(owner)?;
                    let u64_shape = self.intern(Ty::U64, e.span)?;
                    seq::Op::TextAt {
                        owner,
                        index: self.operand(index, u64_shape)?,
                        dest,
                    }
                }
                ("string_try_append", [dst, src]) => {
                    need(
                        self.shapes[shape] == Ty::Bool,
                        e.span,
                        "string_try_append returns bool",
                    )?;
                    let dst = self.borrow_text_mode(dst, true)?;
                    let src = self.borrow_text(src)?;
                    need(dst != src, e.span, "string append owners must be distinct")?;
                    seq::Op::TextAppend {
                        dst,
                        src,
                        success: dest,
                    }
                }
                ("vec_len", [owner]) => {
                    need(self.shapes[shape] == Ty::U64, e.span, "len returns u64")?;
                    let (owner, _) = self.storage(owner, false)?;
                    seq::Op::Len { owner, dest }
                }
                ("vec_at", [owner, index]) => {
                    let (owner, element) = self.storage(owner, false)?;
                    need(
                        element == shape,
                        e.span,
                        "vec_at result must match exact element type",
                    )?;
                    let u64_shape = self.intern(Ty::U64, e.span)?;
                    seq::Op::At {
                        owner,
                        index: self.operand(index, u64_shape)?,
                        dest,
                    }
                }
                _ => {
                    if self.calls.is_some() && !reserved(name) {
                        return self.helper_call(name, args, seq::CallDest::Copy(dest), e.span);
                    }
                    return Err(error(
                        e.span,
                        "unsupported owned sequence primitive or arity",
                    ));
                }
            };
            return self.emit(op, e.span);
        }
        let value = self.operand(e, shape)?;
        self.emit(seq::Op::Copy { dest, value }, e.span)
    }
    fn owner_rhs(&mut self, dest: LocalId, shape: seq::OwnerType, e: &ast::Expr) -> R<()> {
        match &e.kind {
            E::GenericCall {
                name,
                type_args,
                args,
            } if name == "vec_empty" && type_args.len() == 1 && args.is_empty() => {
                let element = self.copy_shape(&type_args[0], e.span)?;
                need(
                    seq::OwnerType::vector(element) == shape,
                    e.span,
                    "vec_empty type argument differs from exact Vec element",
                )?;
                self.emit(seq::Op::Empty { owner: dest }, e.span)
            }
            E::Var(_) => {
                let (source, element) = self.consume(e)?;
                need(
                    element == shape,
                    e.span,
                    "move must preserve exact owner type",
                )?;
                self.emit(seq::Op::Move { source, dest }, e.span)
            }
            E::Call(name, args) if name == "string_into_bytes" => {
                let [source] = args.as_slice() else {
                    return Err(error(e.span, "string_into_bytes takes one String owner"));
                };
                let (source, owner) = self.consume(source)?;
                need(
                    owner == seq::OwnerType::text(shape.shape)
                        && shape == seq::OwnerType::vector(owner.shape),
                    e.span,
                    "string_into_bytes requires String to Vec<u8>",
                )?;
                self.emit(seq::Op::IntoBytes { source, dest }, e.span)
            }
            E::Call(name, args) if self.calls.is_some() && !reserved(name) => {
                self.helper_call(name, args, seq::CallDest::Owner(dest), e.span)
            }
            _ => Err(error(
                e.span,
                "owner requires exact vec_empty::<T>(), consuming move or direct owner helper result",
            )),
        }
    }
    fn scoped_body(&mut self, arm: ScopedArm<'_>, span: Span) -> R<()> {
        need(
            self.scopes.len() < 64,
            span,
            "owned sequence lexical scope limit",
        )?;
        self.at = Some(arm.block);
        self.scopes.push(
            arm.binding
                .into_iter()
                .map(|(name, binding)| (name.to_owned(), binding))
                .collect(),
        );
        self.body(arm.body)?;
        let scope = self.scopes.pop().expect("scope");
        if self.at.is_some() {
            need(
                !scope
                    .values()
                    .any(|b| matches!(b.kind, seq::LocalKind::Owner(_)) && b.available),
                span,
                "live branch-local owner at scope exit; consume or drop explicitly",
            )?;
        }
        Ok(())
    }
    fn branches(
        &mut self,
        condition: &ast::Expr,
        then_body: &[ast::Stmt],
        else_body: &[ast::Stmt],
        span: Span,
    ) -> R<()> {
        let bool_shape = self.intern(Ty::Bool, condition.span)?;
        let condition_value = self.operand(condition, bool_shape)?;
        let then_block = self.block(span)?;
        let else_block = self.block(span)?;
        self.finish(
            seq::Exit::Branch {
                condition: condition_value,
                then_block,
                else_block,
            },
            condition.span,
        );
        self.join_arms(
            ScopedArm {
                block: then_block,
                body: then_body,
                binding: None,
            },
            ScopedArm {
                block: else_block,
                body: else_body,
                binding: None,
            },
            span,
        )
    }
    fn join_arms(&mut self, then_arm: ScopedArm<'_>, else_arm: ScopedArm<'_>, span: Span) -> R<()> {
        let incoming = self.scopes.clone();
        self.scoped_body(then_arm, span)?;
        let then_end = self.at;
        let left = std::mem::replace(&mut self.scopes, incoming);
        self.scoped_body(else_arm, span)?;
        let else_end = self.at;
        if else_end.is_none() {
            self.scopes = left;
        } else if then_end.is_some() {
            need(
                left == self.scopes,
                span,
                "incoming branches disagree on live owner bindings",
            )?;
        }
        if then_end.is_some() || else_end.is_some() {
            let join = self.block(span)?;
            for end in [then_end, else_end].into_iter().flatten() {
                self.at = Some(end);
                self.finish(seq::Exit::Goto(join), span);
            }
            self.at = Some(join);
        }
        Ok(())
    }
    fn utf8_match(
        &mut self,
        scrutinee: &ast::Expr,
        args: &[ast::Expr],
        arms: &[ast::MatchArm],
        span: Span,
    ) -> R<()> {
        need(
            self.calls.is_some(),
            span,
            "owning text is only supported by the closed sequence module checker",
        )?;
        let [source] = args else {
            return Err(error(
                scrutinee.span,
                "string_try_from_utf8 consumes one direct Vec<u8>",
            ));
        };
        let byte = self.intern(Ty::U8, scrutinee.span)?;
        let expected = [
            Type::Named("String".into(), vec![]),
            Type::Named("Vec".into(), vec![Type::U8]),
        ];
        need(
            arms.len() == 2,
            span,
            "UTF-8 conversion requires exactly Ok and Err arms",
        )?;
        let mut ok = None;
        let mut err = None;
        for arm in arms {
            self.charge(arm.span)?;
            need(
                arm.enum_name == "Result" && arm.type_args == expected && arm.bindings.len() == 1,
                arm.span,
                "expected exact Result<String,Vec<u8>> payload patterns",
            )?;
            let dest = match arm.variant.as_str() {
                "Ok" => &mut ok,
                "Err" => &mut err,
                _ => return Err(error(arm.span, "expected Ok or Err")),
            };
            need(
                dest.replace(arm).is_none(),
                arm.span,
                "duplicate UTF-8 conversion arm",
            )?;
        }
        let ok = ok.ok_or_else(|| error(span, "missing UTF-8 Ok arm"))?;
        let err = err.ok_or_else(|| error(span, "missing UTF-8 Err arm"))?;
        let (source, owner) = self.consume(source)?;
        need(
            owner == seq::OwnerType::vector(byte),
            scrutinee.span,
            "UTF-8 conversion consumes exact Vec<u8>",
        )?;
        let ok_kind = seq::LocalKind::Owner(seq::OwnerType::text(byte));
        let err_kind = seq::LocalKind::Owner(seq::OwnerType::vector(byte));
        let ok_dest = self.slot(ok_kind, false, ok.span)?;
        let err_dest = self.slot(err_kind, false, err.span)?;
        let ok_block = self.block(ok.span)?;
        let err_block = self.block(err.span)?;
        self.finish(
            seq::Exit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            },
            scrutinee.span,
        );
        let binding = |id, kind| LocalBinding {
            id,
            kind,
            mutable: false,
            available: true,
        };
        self.join_arms(
            ScopedArm {
                block: ok_block,
                body: &ok.body,
                binding: Some((&ok.bindings[0], binding(ok_dest, ok_kind))),
            },
            ScopedArm {
                block: err_block,
                body: &err.body,
                binding: Some((&err.bindings[0], binding(err_dest, err_kind))),
            },
            span,
        )
    }
    fn conditional_match(
        &mut self,
        scrutinee: &ast::Expr,
        arms: &[ast::MatchArm],
        span: Span,
    ) -> R<()> {
        let E::Call(name, args) = &scrutinee.kind else {
            return Err(error(
                scrutinee.span,
                "expected immediate vec_try_pop or vec_try_replace match",
            ));
        };
        if name == "string_try_from_utf8" {
            return self.utf8_match(scrutinee, args, arms, span);
        }
        let (owner, element, replace) = match (name.as_str(), args.as_slice()) {
            ("vec_try_pop", [owner]) => {
                let (owner, element) = self.borrow_owner(owner, true)?;
                (owner, element, None)
            }
            ("vec_try_replace", [owner, index, value]) => {
                let (owner, element) = self.borrow_owner(owner, true)?;
                let u64_shape = self.intern(Ty::U64, index.span)?;
                let index = self.operand(index, u64_shape)?;
                let value = self.operand(value, element)?;
                (owner, element, Some((index, value)))
            }
            _ => {
                return Err(error(
                    scrutinee.span,
                    "expected immediate vec_try_pop or vec_try_replace with exact arguments",
                ));
            }
        };
        need(
            arms.len() == 2,
            span,
            "sequence outcome requires exactly Some and None arms",
        )?;
        let mut some = None;
        let mut none = None;
        for arm in arms {
            self.charge(arm.span)?;
            let [t] = arm.type_args.as_slice() else {
                return Err(error(
                    arm.span,
                    "sequence outcome pattern requires exact Option::<T>",
                ));
            };
            need(
                arm.enum_name == "Option" && self.copy_shape(t, arm.span)? == element,
                arm.span,
                "sequence outcome pattern must match exact owner element type",
            )?;
            match (arm.variant.as_str(), arm.bindings.as_slice()) {
                ("Some", [_]) => need(some.replace(arm).is_none(), arm.span, "duplicate Some arm")?,
                ("None", []) => need(none.replace(arm).is_none(), arm.span, "duplicate None arm")?,
                _ => {
                    return Err(error(
                        arm.span,
                        "sequence outcome requires Some(value) or None",
                    ));
                }
            }
        }
        let some = some.ok_or_else(|| error(span, "missing Some arm"))?;
        let none = none.ok_or_else(|| error(span, "missing None arm"))?;
        let [name] = some.bindings.as_slice() else {
            unreachable!("checked Some arity")
        };
        // One immutable, newly introduced copy slot. Only the Some edge
        // initializes it. The arm's lexical name never enters the None
        // scope or continuation.
        let kind = seq::LocalKind::Value(element);
        let dest = self.slot(kind, false, some.span)?;
        let binding = LocalBinding {
            id: dest,
            kind,
            mutable: false,
            available: true,
        };
        let some_block = self.block(some.span)?;
        let none_block = self.block(none.span)?;
        let exit = match replace {
            None => seq::Exit::TryPop {
                owner,
                dest,
                some_block,
                none_block,
            },
            Some((index, value)) => seq::Exit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            },
        };
        self.finish(exit, scrutinee.span);
        self.join_arms(
            ScopedArm {
                block: some_block,
                body: &some.body,
                binding: Some((name, binding)),
            },
            ScopedArm {
                block: none_block,
                body: &none.body,
                binding: None,
            },
            span,
        )
    }
    fn body(&mut self, body: &[ast::Stmt]) -> R<()> {
        for stmt in body {
            self.charge(stmt.span)?;
            need(
                self.at.is_some(),
                stmt.span,
                "statement after unconditional return is unsupported",
            )?;
            match &stmt.kind {
                S::Let {
                    name,
                    ty,
                    mutable,
                    value,
                } => {
                    need(
                        !self.scopes.last().expect("scope").contains_key(name),
                        stmt.span,
                        "duplicate local declaration",
                    )?;
                    let t = ty.as_ref().ok_or_else(|| {
                        error(stmt.span, "owned sequence local requires explicit type")
                    })?;
                    let kind = self.local_kind(t, stmt.span)?;
                    let dest = self.slot(kind, *mutable, stmt.span)?;
                    match kind {
                        seq::LocalKind::Value(shape) => self.copy_rhs(dest, shape, value)?,
                        seq::LocalKind::Owner(shape) => self.owner_rhs(dest, shape, value)?,
                        seq::LocalKind::Shared(_) | seq::LocalKind::Exclusive(_) => {
                            return Err(error(stmt.span, "loan roles are formal parameters only"));
                        }
                    }
                    self.scopes.last_mut().expect("scope").insert(
                        name.clone(),
                        LocalBinding {
                            id: dest,
                            kind,
                            mutable: *mutable,
                            available: true,
                        },
                    );
                }
                S::Assign { target, value } => {
                    let b = self.direct(target)?;
                    need(b.mutable, target.span, "immutable local assignment")?;
                    let seq::LocalKind::Value(shape) = b.kind else {
                        return Err(error(target.span, "owner overwrite is unsupported"));
                    };
                    self.copy_rhs(b.id, shape, value)?;
                }
                S::Expr(e) => {
                    let E::Call(name, args) = &e.kind else {
                        return Err(error(e.span, "expected explicit vec_drop statement"));
                    };
                    if matches!(name.as_str(), "vec_drop" | "string_drop") {
                        let [owner] = args.as_slice() else {
                            return Err(error(e.span, "drop takes one owner"));
                        };
                        let (id, owner) = self.consume(owner)?;
                        need(
                            (name == "vec_drop" && owner.flavor == seq::OwnerFlavor::Vector)
                                || (name == "string_drop"
                                    && owner.flavor == seq::OwnerFlavor::Utf8Text),
                            e.span,
                            "drop primitive must match exact owner flavor",
                        )?;
                        self.emit(seq::Op::Drop { owner: id }, e.span)?;
                    } else if self.calls.is_some() && !reserved(name) {
                        self.helper_call(name, args, seq::CallDest::Unit, e.span)?;
                    } else {
                        return Err(error(
                            e.span,
                            "only explicit vec_drop is a statement operation",
                        ));
                    }
                }
                S::If {
                    condition,
                    then_body,
                    else_body,
                } => self.branches(condition, then_body, else_body, stmt.span)?,
                S::Match { scrutinee, arms } => {
                    self.conditional_match(scrutinee, arms, stmt.span)?
                }
                S::Return(value) => {
                    let exit = match (self.result, value) {
                        (seq::FunctionResult::Unit, None) => seq::Exit::Return(None),
                        (seq::FunctionResult::Copy(shape), Some(e)) => {
                            seq::Exit::Return(Some(self.operand(e, shape)?))
                        }
                        (seq::FunctionResult::Owner(shape), Some(e)) => {
                            let (owner, actual) = self.consume(e)?;
                            need(
                                actual == shape,
                                e.span,
                                "returned owner must have exact shape and flavor",
                            )?;
                            seq::Exit::ReturnOwner(owner)
                        }
                        _ => {
                            return Err(error(
                                stmt.span,
                                "return does not match owned sequence signature",
                            ));
                        }
                    };
                    self.finish(exit, stmt.span);
                }
                _ => {
                    return Err(error(
                        stmt.span,
                        "unsupported statement in closed owned sequence profile",
                    ));
                }
            }
        }
        Ok(())
    }
}

fn lower(program: &ast::Program) -> Result<SourceResult, Vec<Diagnostic>> {
    signature(program).map_err(|e| vec![e])?;
    let concrete = mono::preprocess_sequence(program).map_err(|e| vec![e])?;
    let f = signature(&concrete.program).map_err(|e| vec![e])?;
    let declarations = BTreeMap::from([(f.name.as_str(), f)]);
    let nominals = resolve_nominal_catalog(
        &concrete.program,
        &declarations,
        &concrete.record_arguments,
        &concrete.sum_arguments,
        &concrete.function_arguments,
        false,
    )?;
    lower_concrete_source(f, &nominals).map_err(|e| vec![e])
}
fn lower_concrete_source(f: &ast::Function, nominals: &Nominals) -> R<SourceResult> {
    let mut b = SourceBuilder::new(nominals);
    let result = if f.ret == Type::Unit {
        None
    } else {
        Some(copy_type(&f.ret, f.span, nominals)?)
    };
    if let Some(ty) = &result {
        b.result = seq::FunctionResult::Copy(b.intern(ty.clone(), f.span)?);
    }
    let allowed = allowed_returns(f, result.as_ref(), nominals, &mut b.work)?;
    b.body(&f.body)?;
    need(
        b.at.is_none(),
        f.span,
        "all ordinary owned sequence paths must return explicitly",
    )?;
    let spans = b
        .blocks
        .iter()
        .map(|block| {
            (
                block.spans.clone(),
                block.exit.as_ref().expect("terminated").1,
            )
        })
        .collect::<Vec<_>>();
    let graph = seq::SequenceProgram {
        shapes: b.shapes,
        locals: b.locals,
        entry: 0,
        result: b.result.copy_result().expect("closed copy-only result"),
        blocks: b
            .blocks
            .into_iter()
            .map(|draft| seq::Block {
                ops: draft.ops,
                exit: draft.exit.expect("terminated").0,
            })
            .collect(),
    };
    seq::check(&graph).map_err(|d| {
        let at = d
            .block
            .and_then(|id| spans.get(id))
            .map_or(f.span, |(ops, exit)| {
                d.op.and_then(|i| ops.get(i)).copied().unwrap_or(*exit)
            });
        error(
            at,
            format!("owned sequence structural check: {:?}", d.issue),
        )
    })?;
    Ok((graph, allowed))
}
/// Exact typed graph and finite caller-declared allowed results. Structural
/// lowering only; the independent proof must check every ordinary outcome.
pub fn lower_source(program: &ast::Program) -> Result<SourceResult, Vec<Diagnostic>> {
    lower(program)
}

fn module_signature(program: &ast::Program, canonical: bool) -> R<seq::FunctionId> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    need(
        !program.functions.is_empty()
            && program.functions.len() <= seq::MAX_FUNCTIONS
            && program.enums.is_empty(),
        span,
        "owned sequence module requires bounded function declarations and no enum declarations",
    )?;
    reserved_declarations(program, module_reserved)?;
    let mut names = BTreeSet::new();
    let mut entry = None;
    for (id, f) in program.functions.iter().enumerate() {
        need(
            !module_reserved(&f.name) && names.insert(f.name.as_str()),
            f.span,
            "duplicate or reserved owned sequence function name",
        )?;
        let ordinary = canonical && f.effects.is_empty();
        need(
            f.verified
                && !f.is_generic()
                && if ordinary {
                    // The exact ordinary MIR boundary is checked separately by
                    // the canonical constructor. Do not lower its body here.
                    f.total
                } else {
                    !f.total
                        && f.decreases.is_none()
                        && (f.effects.is_empty() || f.effects == [ast::Effect::Alloc])
                },
            f.span,
            if canonical {
                "owned sequence declaration requires verified closed effects and matching domain totality"
            } else {
                "owned sequence module functions require #[verified], no generics/totality, and only abstract Alloc or no effects"
            },
        )?;
        need(
            f.params.len() <= seq::MAX_PARAMS,
            f.span,
            "owned sequence parameter limit",
        )?;
        let mut params = BTreeSet::new();
        for p in &f.params {
            need(
                !p.mutable && params.insert(p.name.as_str()),
                p.span,
                "owned sequence module parameters must be distinct immutable copy, owner or scoped loan bindings",
            )?;
        }
        if !ordinary {
            contract_shape(f, owner_type(&f.ret))?;
        }
        if f.name == "main" {
            need(
                f.params.is_empty() && f.effects == [ast::Effect::Alloc] && !owner_type(&f.ret),
                f.span,
                "owned sequence module main must be parameterless with copy/unit result and effects [Alloc]",
            )?;
            entry = Some(id);
        }
    }
    entry.ok_or_else(|| error(span, "missing owned sequence module main"))
}

type BlockSpans = (Vec<Span>, Span);
struct LoweredBodies {
    shapes: Vec<Ty>,
    bodies: Vec<seq::CanonicalSequenceBody>,
    entry: seq::FunctionId,
    locations: Vec<Vec<BlockSpans>>,
}

fn lower_module_concrete(
    program: &ast::Program,
    entry: seq::FunctionId,
    nominals: &Nominals,
    canonical: bool,
) -> R<LoweredBodies> {
    // All signatures are interned against the same table, before lowering
    // any call site. Extend that table monotonically as local types occur.
    let mut catalog = SourceBuilder::new(nominals);
    let mut signatures = BTreeMap::new();
    for (callee, f) in program.functions.iter().enumerate() {
        let params = f
            .params
            .iter()
            .map(|p| catalog.param_kind(&p.ty, p.span))
            .collect::<R<Vec<_>>>()?;
        let result = if f.ret == Type::Unit {
            seq::FunctionResult::Unit
        } else {
            match catalog.local_kind(&f.ret, f.span)? {
                seq::LocalKind::Value(shape) => seq::FunctionResult::Copy(shape),
                seq::LocalKind::Owner(shape) => seq::FunctionResult::Owner(shape),
                seq::LocalKind::Shared(_) | seq::LocalKind::Exclusive(_) => {
                    return Err(error(f.span, "loan cannot be a function result"));
                }
            }
        };
        signatures.insert(
            f.name.as_str(),
            CallSignature {
                callee,
                params,
                result,
            },
        );
    }

    let mut shapes = catalog.shapes;
    let mut work = catalog.work;
    let mut functions = Vec::with_capacity(program.functions.len());
    let mut locations: Vec<Vec<BlockSpans>> = Vec::with_capacity(program.functions.len());
    let mut local_count = 0usize;
    let mut block_count = 0usize;
    let mut op_count = 0usize;
    for f in &program.functions {
        let sig = &signatures[f.name.as_str()];
        if canonical && f.effects.is_empty() {
            let params = sig
                .params
                .iter()
                .map(|kind| match kind {
                    seq::LocalKind::Value(shape)
                        if matches!(shapes.get(*shape), Some(Ty::U8 | Ty::U64 | Ty::Bool)) =>
                    {
                        Ok(*shape)
                    }
                    _ => Err(error(
                        f.span,
                        "canonical ordinary parameter must be exact scalar Copy",
                    )),
                })
                .collect::<R<Vec<_>>>()?;
            let seq::FunctionResult::Copy(result) = sig.result else {
                return Err(error(
                    f.span,
                    "canonical ordinary result must be exact scalar Copy",
                ));
            };
            need(
                matches!(shapes.get(result), Some(Ty::U8 | Ty::U64 | Ty::Bool)),
                f.span,
                "canonical ordinary result must be exact scalar Copy",
            )?;
            functions.push(seq::CanonicalSequenceBody::Pure(
                seq::SequencePureSignature {
                    name: f.name.clone(),
                    params,
                    result,
                },
            ));
            locations.push(Vec::new());
            continue;
        }
        let mut b = SourceBuilder::new(nominals);
        b.shapes = shapes;
        b.work = work;
        b.calls = Some(&signatures);
        b.result = sig.result;

        let mut params = Vec::with_capacity(f.params.len());
        for (p, &kind) in f.params.iter().zip(&sig.params) {
            let id = b.slot(kind, false, p.span)?;
            params.push(id);
            b.scopes[0].insert(
                p.name.clone(),
                LocalBinding {
                    id,
                    kind,
                    mutable: false,
                    available: true,
                },
            );
        }
        let returns = {
            let param_kinds = f
                .params
                .iter()
                .zip(params.iter().zip(&sig.params))
                .map(|(p, (&id, &kind))| (p.name.as_str(), (id, kind)))
                .collect::<BTreeMap<_, _>>();
            if let seq::FunctionResult::Owner(shape) = b.result {
                owner_contract::parse(f, shape, &param_kinds, &b.shapes, nominals, &mut b.work)?
            } else {
                let param_types = param_kinds
                    .iter()
                    .filter_map(|(&name, &(id, kind))| match kind {
                        seq::LocalKind::Value(shape) => Some((name, (id, &b.shapes[shape]))),
                        seq::LocalKind::Owner(_)
                        | seq::LocalKind::Shared(_)
                        | seq::LocalKind::Exclusive(_) => None,
                    })
                    .collect::<BTreeMap<_, _>>();
                return_relation(
                    f,
                    b.result
                        .copy_result()
                        .expect("copy/unit result")
                        .map(|id| &b.shapes[id]),
                    &param_types,
                    nominals,
                    &mut b.work,
                )?
            }
        };
        b.body(&f.body)?;
        need(
            b.at.is_none(),
            f.span,
            "all ordinary owned sequence paths must return explicitly",
        )?;
        local_count += b.locals.len();
        block_count += b.blocks.len();
        op_count += b.ops;
        need(
            local_count <= seq::MAX_LOCALS
                && block_count <= seq::MAX_BLOCKS
                && op_count <= seq::MAX_OPS,
            f.span,
            "owned sequence module aggregate graph limit",
        )?;
        locations.push(
            b.blocks
                .iter()
                .map(|block| {
                    (
                        block.spans.clone(),
                        block.exit.as_ref().expect("terminated").1,
                    )
                })
                .collect(),
        );
        functions.push(seq::CanonicalSequenceBody::Sequence(
            seq::SequenceFunction {
                name: f.name.clone(),
                params,
                locals: b.locals,
                entry: 0,
                blocks: b
                    .blocks
                    .into_iter()
                    .map(|draft| seq::Block {
                        ops: draft.ops,
                        exit: draft.exit.expect("terminated").0,
                    })
                    .collect(),
                result: b.result,
                effects: f.effects.clone(),
                returns,
            },
        ));
        shapes = b.shapes;
        work = b.work;
    }

    Ok(LoweredBodies {
        shapes,
        bodies: functions,
        entry,
        locations,
    })
}

fn module_diagnostic(
    program: &ast::Program,
    entry: seq::FunctionId,
    locations: &[Vec<BlockSpans>],
    d: seq::ModuleDiagnostic,
) -> Diagnostic {
    let mut span = program.functions[entry].span;
    if let Some(id) = d.function {
        span = program.functions[id].span;
        if let Some((ops, exit)) = d.block.and_then(|block| locations[id].get(block)) {
            span = d.op.and_then(|i| ops.get(i)).copied().unwrap_or(*exit);
        }
    }
    error(
        span,
        format!("owned sequence module structural check: {:?}", d.issue),
    )
}

/// Explicit source route for the closed typed sequence module. No source
/// request is routed here implicitly; the legacy single-frame lowerer
/// remains distinct. This is structural admission, not a proof of any
/// dynamic helper postcondition or execution authority.
pub fn lower_module(program: &ast::Program) -> Result<seq::SequenceModule, Vec<Diagnostic>> {
    module_signature(program, false).map_err(|e| vec![e])?;
    let concrete = mono::preprocess_sequence_module(program).map_err(|e| vec![e])?;
    let entry = module_signature(&concrete.program, false).map_err(|e| vec![e])?;
    let declarations = concrete
        .program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let nominals = resolve_nominal_catalog(
        &concrete.program,
        &declarations,
        &concrete.record_arguments,
        &concrete.sum_arguments,
        &concrete.function_arguments,
        false,
    )?;
    let lowered =
        lower_module_concrete(&concrete.program, entry, &nominals, false).map_err(|e| vec![e])?;
    let functions = lowered
        .bodies
        .into_iter()
        .map(|body| match body {
            seq::CanonicalSequenceBody::Sequence(body) => Ok(body),
            seq::CanonicalSequenceBody::Pure(_) => Err(error(
                Span::default(),
                "unexpected external signature in closed sequence",
            )),
        })
        .collect::<R<Vec<_>>>()
        .map_err(|e| vec![e])?;
    let module = seq::SequenceModule {
        shapes: lowered.shapes,
        functions,
        entry: lowered.entry,
    };
    seq::check_module(&module).map_err(|d| {
        vec![module_diagnostic(
            &concrete.program,
            entry,
            &lowered.locations,
            d,
        )]
    })?;
    Ok(module)
}

/// Private lowering seam for one canonical source snapshot. It receives the
/// same parsed declarations used by the ordinary projection, not a rewritten
/// source string or a caller-provided signature table.
pub(crate) fn lower_canonical_bodies(
    program: &ast::Program,
) -> Result<
    (
        seq::CanonicalSequenceBodies,
        seq::CheckedCanonicalSequenceBodies,
    ),
    Vec<Diagnostic>,
> {
    let source_entry = module_signature(program, true).map_err(|e| vec![e])?;
    let concrete = mono::preprocess_sequence_module(program).map_err(|e| vec![e])?;
    let entry = module_signature(&concrete.program, true).map_err(|e| vec![e])?;
    need(
        source_entry == entry
            && concrete.program.functions.len() == program.functions.len()
            && concrete
                .program
                .functions
                .iter()
                .zip(&program.functions)
                .all(|(a, b)| a.name == b.name && a.effects == b.effects),
        Span::default(),
        "canonical sequence specialization may not change function identities",
    )
    .map_err(|e| vec![e])?;
    let declarations = concrete
        .program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let nominals = resolve_nominal_catalog(
        &concrete.program,
        &declarations,
        &concrete.record_arguments,
        &concrete.sum_arguments,
        &concrete.function_arguments,
        false,
    )?;
    let lowered =
        lower_module_concrete(&concrete.program, entry, &nominals, true).map_err(|e| vec![e])?;
    let module = seq::CanonicalSequenceBodies {
        shapes: lowered.shapes,
        bodies: lowered.bodies,
        entry: lowered.entry,
    };
    let checked = seq::check_canonical_bodies(&module).map_err(|d| {
        vec![module_diagnostic(
            &concrete.program,
            entry,
            &lowered.locations,
            d,
        )]
    })?;
    Ok((module, checked))
}

//! Strict source boundary for the first closed byte-buffer program.
use super::{
    Block, BufferFunction, Exit, LocalType, MAX_OWNERS, Op, Operand, OwnerKind, check, check_file,
    check_multi,
};
use crate::ownership::cfg::Location;
use crate::{BlockId, LocalId};
use rable_syntax::{self as ast, BinOp, Diagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, Diagnostic>;

// Finite source expansion limits; these are not proof-engine budgets.
const MAX_RANGE_ITERATIONS: u64 = 32;
const MAX_LOWER_STEPS: usize = 2048;
const MAX_LOCALS: usize = 512;
const MAX_BLOCKS: usize = 512;
const MAX_OPS: usize = 1024;
const MAX_SCOPE_DEPTH: usize = 64;

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: message.into(),
    }
}

fn local_type(ty: &Type, span: Span) -> Result<LocalType> {
    match ty {
        Type::U8 => Ok(LocalType::U8),
        Type::U64 => Ok(LocalType::U64),
        Type::Bool => Ok(LocalType::Bool),
        Type::Named(name, args) if name == "Vec" && args == &[Type::U8] => Ok(LocalType::Owner),
        Type::Named(name, args) if name == "String" && args.is_empty() => Ok(LocalType::Owner),
        Type::Named(name, args) if name == "File" && args.is_empty() => Ok(LocalType::File),
        _ => Err(error(
            span,
            "byte-buffer profile supports only Vec<u8>, String, u8, u64 and bool locals",
        )),
    }
}

fn literal(expr: &Expr, ty: LocalType) -> Result<Operand> {
    match (&expr.kind, ty) {
        (ExprKind::Int(n), LocalType::U8) => u8::try_from(*n).ok().map(Operand::U8),
        (ExprKind::Int(n), LocalType::U64) => u64::try_from(*n).ok().map(Operand::U64),
        (ExprKind::Bool(b), LocalType::Bool) => Some(Operand::Bool(*b)),
        _ => None,
    }
    .ok_or_else(|| error(expr.span, "expected a literal within the exact scalar type"))
}

fn contract(expr: &Expr, ty: LocalType, out: &mut Vec<Option<Operand>>) -> Result<()> {
    match &expr.kind {
        ExprKind::Binary(BinOp::Or, lhs, rhs) => {
            contract(lhs, ty, out)?;
            contract(rhs, ty, out)
        }
        ExprKind::Binary(BinOp::Eq, lhs, rhs) if lhs.kind == ExprKind::Result => {
            let value = Some(literal(rhs, ty)?);
            if !out.contains(&value) {
                out.push(value);
            }
            Ok(())
        }
        _ => Err(error(
            expr.span,
            "expected a disjunction of result == typed-literal equalities",
        )),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Availability {
    Available,
    Moved,
    Dropped,
    Conditional,
}

#[derive(Clone, Copy)]
struct Binding {
    id: LocalId,
    ty: LocalType,
    mutable: bool,
    availability: Availability,
    kind: Option<OwnerKind>,
}

#[derive(Clone, Default)]
struct Draft {
    ops: Vec<Op>,
    spans: Vec<Span>,
    exit: Option<(Exit, Span)>,
}

#[derive(Clone)]
struct Builder {
    locals: Vec<LocalType>,
    scopes: Vec<BTreeMap<String, Binding>>,
    blocks: Vec<Draft>,
    at: Option<BlockId>,
    return_type: Option<LocalType>,
    steps: usize,
    emitted: usize,
    loop_depth: usize,
    owner_limit: usize,
    file_profile: bool,
}

impl Builder {
    fn new(return_type: Option<LocalType>, owner_limit: usize, file_profile: bool) -> Self {
        Self {
            locals: vec![],
            scopes: vec![BTreeMap::new()],
            blocks: vec![Draft::default()],
            at: Some(0),
            return_type,
            steps: 0,
            emitted: 0,
            loop_depth: 0,
            owner_limit,
            file_profile,
        }
    }

    fn lookup(&self, name: &str, span: Span) -> Result<Binding> {
        let binding = self
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name).copied())
            .ok_or_else(|| error(span, format!("unknown local '{name}'")))?;
        match binding.availability {
            Availability::Available => Ok(binding),
            Availability::Moved => Err(error(
                span,
                format!("UseAfterMove: owner '{name}' was moved"),
            )),
            Availability::Dropped => Err(error(
                span,
                format!("ClosedStorage: owner '{name}' was dropped"),
            )),
            Availability::Conditional => Err(error(
                span,
                format!("owner '{name}' is not available on all incoming paths"),
            )),
        }
    }

    fn consume_name(
        &mut self,
        expr: &Expr,
        state: Availability,
        kind: OwnerKind,
    ) -> Result<Binding> {
        let binding = self.direct(expr)?;
        if binding.kind != Some(kind) {
            return Err(error(
                expr.span,
                "owner type mismatch (Vec<u8> versus String)",
            ));
        }
        let ExprKind::Var(name) = &expr.kind else {
            unreachable!("direct binding")
        };
        let source = self
            .scopes
            .iter_mut()
            .rev()
            .find_map(|s| s.get_mut(name))
            .expect("resolved binding in scope");
        source.availability = state;
        Ok(binding)
    }

    fn direct(&self, expr: &Expr) -> Result<Binding> {
        let ExprKind::Var(name) = &expr.kind else {
            return Err(error(expr.span, "expected a direct local"));
        };
        self.lookup(name, expr.span)
    }

    fn scalar(&self, expr: &Expr, ty: LocalType) -> Result<Operand> {
        if matches!(ty, LocalType::Owner | LocalType::File) {
            return Err(error(expr.span, "owners are not scalar operands"));
        }
        if let ExprKind::Var(name) = &expr.kind {
            let binding = self.lookup(name, expr.span)?;
            if binding.ty != ty {
                return Err(error(expr.span, "local has the wrong scalar type"));
            }
            Ok(Operand::Local(binding.id))
        } else {
            literal(expr, ty)
        }
    }

    fn equality(&self, left: &Expr, right: &Expr) -> Result<(Operand, Operand)> {
        let typed = |expr: &Expr| -> Result<Option<LocalType>> {
            match &expr.kind {
                ExprKind::Var(name) => Ok(Some(self.lookup(name, expr.span)?.ty)),
                ExprKind::Bool(_) => Ok(Some(LocalType::Bool)),
                _ => Ok(None),
            }
        };
        let ty = typed(left)?.or(typed(right)?).ok_or_else(|| {
            error(
                left.span,
                "scalar equality needs a typed local or bool operand",
            )
        })?;
        Ok((self.scalar(left, ty)?, self.scalar(right, ty)?))
    }

    fn mutable_byte(&self, expr: &Expr) -> Result<LocalId> {
        let ExprKind::Borrow {
            mutable: true,
            expr: target,
        } = &expr.kind
        else {
            return Err(error(
                expr.span,
                "io_read_byte requires &mut of a direct byte local",
            ));
        };
        let binding = self.direct(target)?;
        if binding.ty != LocalType::U8 || !binding.mutable {
            return Err(error(
                target.span,
                "io_read_byte requires a mutable u8 local",
            ));
        }
        Ok(binding.id)
    }

    fn owner(&self, expr: &Expr, mode: Option<bool>, kind: OwnerKind) -> Result<LocalId> {
        let target = match mode {
            None => expr,
            Some(expected) => {
                let ExprKind::Borrow {
                    mutable,
                    expr: target,
                } = &expr.kind
                else {
                    return Err(error(expr.span, "expected a direct borrow of the owner"));
                };
                if *mutable != expected {
                    return Err(error(expr.span, "incorrect mutability for owner borrow"));
                }
                target
            }
        };
        let binding = self.direct(target)?;
        if binding.kind != Some(kind) {
            return Err(error(
                target.span,
                "owner type mismatch (Vec<u8> versus String)",
            ));
        }
        if mode == Some(true) && !binding.mutable {
            return Err(error(target.span, "owner is immutable"));
        }
        Ok(binding.id)
    }

    fn file_operation(&self, span: Span) -> Result<()> {
        if !self.file_profile || self.loop_depth != 0 {
            return Err(error(
                span,
                "File operations require the separate acyclic File profile outside ranges",
            ));
        }
        Ok(())
    }

    fn path(&self, expr: &Expr) -> Result<LocalId> {
        self.file_operation(expr.span)?;
        let ExprKind::Borrow {
            mutable: false,
            expr: target,
        } = &expr.kind
        else {
            return Err(error(
                expr.span,
                "expected shared borrow of a direct Vec<u8> or String path",
            ));
        };
        let binding = self.direct(target)?;
        if binding.ty != LocalType::Owner || binding.kind.is_none() {
            return Err(error(target.span, "expected Vec<u8> or String path owner"));
        }
        Ok(binding.id)
    }

    fn borrowed_file(&self, expr: &Expr) -> Result<LocalId> {
        self.file_operation(expr.span)?;
        let ExprKind::Borrow {
            mutable: true,
            expr: target,
        } = &expr.kind
        else {
            return Err(error(expr.span, "expected &mut of a direct File owner"));
        };
        let binding = self.direct(target)?;
        if binding.ty != LocalType::File || !binding.mutable {
            return Err(error(target.span, "expected mutable File owner"));
        }
        Ok(binding.id)
    }

    fn actual_count(&self, expr: &Expr) -> Result<LocalId> {
        let ExprKind::Borrow {
            mutable: true,
            expr: target,
        } = &expr.kind
        else {
            return Err(error(
                expr.span,
                "expected &mut of a direct u64 count local",
            ));
        };
        let binding = self.direct(target)?;
        if binding.ty != LocalType::U64 || !binding.mutable {
            return Err(error(target.span, "expected mutable u64 count local"));
        }
        Ok(binding.id)
    }

    fn consume_file(&mut self, expr: &Expr, state: Availability) -> Result<LocalId> {
        self.file_operation(expr.span)?;
        let binding = self.direct(expr)?;
        if binding.ty != LocalType::File {
            return Err(error(expr.span, "expected direct File owner"));
        }
        let ExprKind::Var(name) = &expr.kind else {
            unreachable!("direct binding")
        };
        self.scopes
            .iter_mut()
            .rev()
            .find_map(|s| s.get_mut(name))
            .expect("resolved File binding")
            .availability = state;
        Ok(binding.id)
    }

    fn charge(&mut self, span: Span) -> Result<()> {
        self.steps += 1;
        self.check_limits(span)
    }

    fn check_limits(&self, span: Span) -> Result<()> {
        if self.steps > MAX_LOWER_STEPS
            || self.locals.len() > MAX_LOCALS
            || self.blocks.len() > MAX_BLOCKS
            || self.emitted > MAX_OPS
        {
            return Err(error(span, "byte-buffer source expansion limit exceeded"));
        }
        Ok(())
    }

    fn emit(&mut self, op: Op, span: Span) {
        self.emitted += 1;
        let block = &mut self.blocks[self.at.expect("active statement block")];
        block.ops.push(op);
        block.spans.push(span);
    }

    fn terminate(&mut self, exit: Exit, span: Span) {
        let block = &mut self.blocks[self.at.take().expect("active statement block")];
        block.exit = Some((exit, span));
    }

    fn block(&mut self) -> BlockId {
        let id = self.blocks.len();
        self.blocks.push(Draft::default());
        id
    }

    fn rhs(&mut self, dest: Binding, expr: &Expr) -> Result<()> {
        if matches!(dest.ty, LocalType::Owner | LocalType::File) {
            return Err(error(
                expr.span,
                "owner must be created with a mutable Vec<u8> declaration",
            ));
        }
        let op = if let ExprKind::Binary(BinOp::Eq, left, right) = &expr.kind {
            if dest.ty != LocalType::Bool {
                return Err(error(expr.span, "equality requires a bool destination"));
            }
            let (left, right) = self.equality(left, right)?;
            Op::Eq {
                dest: dest.id,
                left,
                right,
            }
        } else if let ExprKind::Call(name, args) = &expr.kind {
            match (name.as_str(), args.as_slice(), dest.ty) {
                ("file_path_valid", [path], LocalType::Bool) => Op::PathValid {
                    path: self.path(path)?,
                    dest: dest.id,
                },
                ("file_read_into", [file, owner, requested, actual], LocalType::U8) => {
                    Op::FileReadInto {
                        file: self.borrowed_file(file)?,
                        owner: self.owner(owner, Some(true), OwnerKind::Bytes)?,
                        requested: self.scalar(requested, LocalType::U64)?,
                        actual: self.actual_count(actual)?,
                        status: dest.id,
                    }
                }
                ("file_close", [file], LocalType::Bool) => Op::FileClose {
                    file: self.consume_file(file, Availability::Dropped)?,
                    success: dest.id,
                },
                ("io_read_byte", [byte], LocalType::U8) => Op::ReadStdinByte {
                    byte: self.mutable_byte(byte)?,
                    status: dest.id,
                },
                ("io_write_byte", [byte], LocalType::Bool) => Op::WriteStdoutByte {
                    byte: self.scalar(byte, LocalType::U8)?,
                    success: dest.id,
                },
                ("vec_try_reserve", [owner, capacity], LocalType::Bool) => Op::ReserveTo {
                    owner: self.owner(owner, Some(true), OwnerKind::Bytes)?,
                    capacity: self.scalar(capacity, LocalType::U64)?,
                    success: dest.id,
                },
                ("vec_try_extend", [dst, src], LocalType::Bool) => Op::AppendOwner {
                    dst: self.owner(dst, Some(true), OwnerKind::Bytes)?,
                    src: self.owner(src, Some(false), OwnerKind::Bytes)?,
                    success: dest.id,
                },
                ("string_try_append", [dst, src], LocalType::Bool) => Op::AppendOwner {
                    dst: self.owner(dst, Some(true), OwnerKind::Text)?,
                    src: self.owner(src, Some(false), OwnerKind::Text)?,
                    success: dest.id,
                },
                ("vec_try_push", [owner, byte], LocalType::Bool) => Op::Push {
                    owner: self.owner(owner, Some(true), OwnerKind::Bytes)?,
                    byte: self.scalar(byte, LocalType::U8)?,
                    success: dest.id,
                },
                ("vec_len", [owner], LocalType::U64) => Op::Len {
                    owner: self.owner(owner, Some(false), OwnerKind::Bytes)?,
                    dest: dest.id,
                },
                ("vec_utf8_valid", [owner], LocalType::Bool) => Op::Utf8Valid {
                    owner: self.owner(owner, Some(false), OwnerKind::Bytes)?,
                    dest: dest.id,
                },
                ("string_byte_len", [owner], LocalType::U64) => Op::Len {
                    owner: self.owner(owner, Some(false), OwnerKind::Text)?,
                    dest: dest.id,
                },
                ("string_byte_at", [owner, index], LocalType::U8) => Op::At {
                    owner: self.owner(owner, Some(false), OwnerKind::Text)?,
                    index: self.scalar(index, LocalType::U64)?,
                    dest: dest.id,
                },
                ("vec_at", [owner, index], LocalType::U8) => Op::At {
                    owner: self.owner(owner, Some(false), OwnerKind::Bytes)?,
                    index: self.scalar(index, LocalType::U64)?,
                    dest: dest.id,
                },
                _ => {
                    return Err(error(
                        expr.span,
                        "unsupported byte-buffer call, result type, or argument list",
                    ));
                }
            }
        } else {
            Op::Assign {
                dest: dest.id,
                value: self.scalar(expr, dest.ty)?,
            }
        };
        self.emit(op, expr.span);
        Ok(())
    }

    fn result_args(args: &[Type]) -> bool {
        args == [
            Type::Named("String".into(), vec![]),
            Type::Named("Vec".into(), vec![Type::U8]),
        ]
    }

    fn file_result_args(args: &[Type]) -> bool {
        args == [Type::Named("File".into(), vec![]), Type::U8]
    }

    fn try_file(&mut self, expr: &Expr) -> Result<(LocalId, LocalId, LocalId)> {
        self.file_operation(expr.span)?;
        let ExprKind::Call(name, args) = &expr.kind else {
            return Err(error(
                expr.span,
                "expected direct file_open_readonly(&path)",
            ));
        };
        let [path] = args.as_slice() else {
            return Err(error(expr.span, "expected one path argument"));
        };
        if name != "file_open_readonly" {
            return Err(error(expr.span, "expected file_open_readonly(&path)"));
        }
        let path = self.path(path)?;
        if self.locals.contains(&LocalType::File) {
            return Err(error(
                expr.span,
                "File profile permits exactly one open site",
            ));
        }
        let file = self.locals.len();
        self.locals.push(LocalType::File);
        let err = self.locals.len();
        self.locals.push(LocalType::U8);
        Ok((path, file, err))
    }

    fn try_owner(&mut self, expr: &Expr) -> Result<LocalId> {
        let ExprKind::Call(name, args) = &expr.kind else {
            return Err(error(
                expr.span,
                "expected direct string_try_from_utf8(owner)",
            ));
        };
        let [source] = args.as_slice() else {
            return Err(error(expr.span, "expected string_try_from_utf8(owner)"));
        };
        if name != "string_try_from_utf8" {
            return Err(error(expr.span, "expected string_try_from_utf8(owner)"));
        }
        if self.loop_depth != 0 {
            return Err(error(
                expr.span,
                "owning Result inside effect ranges is unsupported",
            ));
        }
        Ok(self
            .consume_name(source, Availability::Moved, OwnerKind::Bytes)?
            .id)
    }

    fn payload_body(&mut self, arm: &ast::MatchArm, binding: Binding) -> Result<()> {
        if self.scopes.len() >= MAX_SCOPE_DEPTH {
            return Err(error(arm.span, "byte-buffer scope limit exceeded"));
        }
        self.scopes
            .push(BTreeMap::from([(arm.bindings[0].clone(), binding)]));
        self.body(&arm.body)?;
        self.scopes.pop();
        Ok(())
    }

    fn join_arms(
        &mut self,
        then_end: Option<BlockId>,
        then_scopes: Vec<BTreeMap<String, Binding>>,
        else_end: Option<BlockId>,
        span: Span,
    ) {
        if else_end.is_none() {
            self.scopes = then_scopes;
        } else if then_end.is_some() {
            for (left, right) in then_scopes.iter().zip(&mut self.scopes) {
                for (name, binding) in right {
                    let old = left.get(name).expect("same outer lexical scope");
                    if old.availability != binding.availability {
                        binding.availability = Availability::Conditional;
                    }
                }
            }
        }
        if then_end.is_some() || else_end.is_some() {
            let join = self.block();
            for end in [then_end, else_end].into_iter().flatten() {
                self.at = Some(end);
                self.terminate(Exit::Goto(join), span);
            }
            self.at = Some(join);
        }
    }

    fn match_arms(
        arms: &[ast::MatchArm],
        span: Span,
        file: bool,
    ) -> Result<(&ast::MatchArm, &ast::MatchArm)> {
        if arms.len() != 2 {
            return Err(error(
                span,
                "owning Result requires exhaustive Ok and Err arms",
            ));
        }
        let mut ok = None;
        let mut err = None;
        for arm in arms {
            if arm.enum_name != "Result"
                || !(if file {
                    Self::file_result_args(&arm.type_args)
                } else {
                    Self::result_args(&arm.type_args)
                })
                || arm.bindings.len() != 1
            {
                return Err(error(
                    arm.span,
                    if file {
                        "expected exact Result<File, u8> variant with one payload binder"
                    } else {
                        "expected exact Result<String, Vec<u8>> variant with one payload binder"
                    },
                ));
            }
            let target = match arm.variant.as_str() {
                "Ok" => &mut ok,
                "Err" => &mut err,
                _ => return Err(error(arm.span, "expected Ok or Err variant")),
            };
            if target.replace(arm).is_some() {
                return Err(error(arm.span, "duplicate owning Result match arm"));
            }
        }
        let (Some(ok), Some(err)) = (ok, err) else {
            return Err(error(
                span,
                "owning Result requires exhaustive Ok and Err arms",
            ));
        };
        Ok((ok, err))
    }

    fn owning_match(&mut self, owner: LocalId, arms: &[ast::MatchArm], span: Span) -> Result<()> {
        let (ok, err) = Self::match_arms(arms, span, false)?;
        let ok_block = self.block();
        let err_block = self.block();
        self.terminate(
            Exit::TryIntoText {
                owner,
                ok_block,
                err_block,
            },
            span,
        );
        let incoming_scopes = self.scopes.clone();
        self.at = Some(ok_block);
        self.payload_body(
            ok,
            Binding {
                id: owner,
                ty: LocalType::Owner,
                mutable: false,
                availability: Availability::Available,
                kind: Some(OwnerKind::Text),
            },
        )?;
        let ok_end = self.at;
        let ok_scopes = std::mem::replace(&mut self.scopes, incoming_scopes);
        self.at = Some(err_block);
        self.payload_body(
            err,
            Binding {
                id: owner,
                ty: LocalType::Owner,
                mutable: false,
                availability: Availability::Available,
                kind: Some(OwnerKind::Bytes),
            },
        )?;
        let err_end = self.at;
        self.join_arms(ok_end, ok_scopes, err_end, span);
        Ok(())
    }

    fn file_match(
        &mut self,
        path: LocalId,
        file: LocalId,
        error: LocalId,
        arms: &[ast::MatchArm],
        span: Span,
    ) -> Result<()> {
        let (ok, err) = Self::match_arms(arms, span, true)?;
        let ok_block = self.block();
        let err_block = self.block();
        self.terminate(
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            },
            span,
        );
        let incoming_scopes = self.scopes.clone();
        self.at = Some(ok_block);
        self.payload_body(
            ok,
            Binding {
                id: file,
                ty: LocalType::File,
                mutable: false,
                availability: Availability::Available,
                kind: None,
            },
        )?;
        let ok_end = self.at;
        let ok_scopes = std::mem::replace(&mut self.scopes, incoming_scopes);
        self.at = Some(err_block);
        self.payload_body(
            err,
            Binding {
                id: error,
                ty: LocalType::U8,
                mutable: false,
                availability: Availability::Available,
                kind: None,
            },
        )?;
        let err_end = self.at;
        self.join_arms(ok_end, ok_scopes, err_end, span);
        Ok(())
    }

    fn body(&mut self, stmts: &[Stmt]) -> Result<()> {
        let mut iter = stmts.iter();
        while let Some(stmt) = iter.next() {
            if self.at.is_none() {
                return Err(error(
                    stmt.span,
                    "statements after unconditional return are unsupported",
                ));
            }
            self.charge(stmt.span)?;
            if let StmtKind::Let {
                name,
                ty: Some(Type::Named(result, args)),
                mutable,
                value,
            } = &stmt.kind
                && result == "Result"
            {
                let file = Self::file_result_args(args);
                if *mutable || !(Self::result_args(args) || (file && self.file_profile)) {
                    return Err(error(
                        stmt.span,
                        "expected immutable Result binding with supported owning type arguments",
                    ));
                }
                if self.scopes.last().expect("scope").contains_key(name) {
                    return Err(error(stmt.span, format!("duplicate local '{name}'")));
                }
                let next = iter.next().ok_or_else(|| {
                    error(
                        stmt.span,
                        "owning Result requires immediate consuming match",
                    )
                })?;
                let StmtKind::Match { scrutinee, arms } = &next.kind else {
                    return Err(error(
                        next.span,
                        "owning Result requires immediate consuming match",
                    ));
                };
                if !matches!(&scrutinee.kind,ExprKind::Var(n) if n==name) {
                    return Err(error(
                        scrutinee.span,
                        "match must consume the exact owning Result binding",
                    ));
                }
                let opened = if file {
                    Some(self.try_file(value)?)
                } else {
                    None
                };
                let owner = match opened {
                    Some((_, file, _)) => file,
                    None => self.try_owner(value)?,
                };
                // The wrapper has no physical payload slot. Retain its consumed
                // lexical name to reject reuse and prevent shadow resurrection.
                self.scopes.last_mut().expect("scope").insert(
                    name.clone(),
                    Binding {
                        id: owner,
                        ty: if file {
                            LocalType::File
                        } else {
                            LocalType::Owner
                        },
                        mutable: false,
                        availability: Availability::Moved,
                        kind: None,
                    },
                );
                self.charge(next.span)?;
                if let Some((path, file, error)) = opened {
                    self.file_match(path, file, error, arms, next.span)?;
                } else {
                    self.owning_match(owner, arms, next.span)?;
                }
            } else {
                self.statement(stmt)?;
            }
            self.check_limits(stmt.span)?;
        }
        Ok(())
    }
    fn scoped_body(&mut self, stmts: &[Stmt]) -> Result<()> {
        if self.scopes.len() >= MAX_SCOPE_DEPTH {
            return Err(error(
                stmts.first().map_or(Span::default(), |s| s.span),
                "byte-buffer scope limit exceeded",
            ));
        }
        self.scopes.push(BTreeMap::new());
        self.body(stmts)?;
        self.scopes.pop();
        Ok(())
    }

    fn range_iteration(&mut self, name: &str, value: u64, body: &[Stmt], span: Span) -> Result<()> {
        if self.scopes.len() >= MAX_SCOPE_DEPTH {
            return Err(error(span, "byte-buffer scope limit exceeded"));
        }
        self.charge(span)?;
        let id = self.locals.len();
        self.locals.push(LocalType::U64);
        self.emit(
            Op::Assign {
                dest: id,
                value: Operand::U64(value),
            },
            span,
        );
        self.scopes.push(BTreeMap::from([(
            name.to_owned(),
            Binding {
                id,
                ty: LocalType::U64,
                mutable: false,
                availability: Availability::Available,
                kind: None,
            },
        )]));
        self.loop_depth += 1;
        self.body(body)?;
        self.loop_depth -= 1;
        self.scopes.pop();
        self.check_limits(span)
    }

    fn range(&mut self, stmt: &Stmt) -> Result<()> {
        let StmtKind::ForRange {
            name,
            ty,
            start,
            end,
            invariants,
            body,
        } = &stmt.kind
        else {
            unreachable!("range called only for ForRange");
        };
        if *ty != Type::U64 {
            return Err(error(stmt.span, "effect range requires u64 induction type"));
        }
        if !invariants.is_empty() {
            return Err(error(
                stmt.span,
                "effect range invariants are not supported by static expansion",
            ));
        }
        let (Operand::U64(lo), Operand::U64(hi)) = (
            literal(start, LocalType::U64)?,
            literal(end, LocalType::U64)?,
        ) else {
            unreachable!("exact u64 literal parser");
        };
        if hi.saturating_sub(lo) > MAX_RANGE_ITERATIONS {
            return Err(error(stmt.span, "effect range exceeds 32 iterations"));
        }
        if hi <= lo {
            // Validate syntax and types of the zero-iteration body without
            // emitting its operations or changing the live lexical bindings.
            // Charge scratch validation to the same global work budget.
            let mut probe = self.clone();
            probe.range_iteration(name, lo, body, stmt.span)?;
            self.steps = probe.steps;
        } else {
            for i in lo..hi {
                self.range_iteration(name, i, body, stmt.span)?;
                if self.at.is_none() {
                    // Every path through this iteration has returned.
                    // Further copies of the body would have no execution.
                    break;
                }
            }
        }
        Ok(())
    }

    fn statement(&mut self, stmt: &Stmt) -> Result<()> {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ty,
                mutable,
                value,
            } => {
                if self
                    .scopes
                    .last()
                    .expect("lexical scope")
                    .contains_key(name)
                {
                    return Err(error(stmt.span, format!("duplicate local '{name}'")));
                }
                let source_ty = ty
                    .as_ref()
                    .ok_or_else(|| error(stmt.span, "explicit local type required"))?;
                let ty = local_type(source_ty, stmt.span)?;
                let kind = if ty == LocalType::Owner {
                    Some(match source_ty {
                        Type::Named(name, _) if name == "String" => OwnerKind::Text,
                        _ => OwnerKind::Bytes,
                    })
                } else {
                    None
                };
                let mut dest = Binding {
                    id: self.locals.len(),
                    ty,
                    mutable: *mutable,
                    availability: Availability::Available,
                    kind,
                };
                if ty == LocalType::File {
                    dest.id = self.consume_file(value, Availability::Moved)?;
                    self.scopes
                        .last_mut()
                        .expect("scope")
                        .insert(name.clone(), dest);
                    return Ok(());
                }
                if ty == LocalType::Owner {
                    if self.loop_depth != 0 {
                        return Err(error(
                            stmt.span,
                            "owner declarations inside effect ranges are unsupported",
                        ));
                    }
                    if matches!(value.kind, ExprKind::Var(_)) {
                        // This admission profile has one physical owner slot.
                        // A source move changes the only usable lexical name,
                        // not the allocation identity or the native slot.
                        dest.id = self
                            .consume_name(value, Availability::Moved, kind.expect("owner kind"))?
                            .id;
                        self.scopes
                            .last_mut()
                            .expect("lexical scope")
                            .insert(name.clone(), dest);
                        return Ok(());
                    }
                    if let ExprKind::Call(call, args) = &value.kind {
                        let conversion = match (call.as_str(), args.as_slice(), kind) {
                            ("string_from_verified_utf8", [source], Some(OwnerKind::Text)) => {
                                Some((source, OwnerKind::Bytes))
                            }
                            ("string_into_bytes", [source], Some(OwnerKind::Bytes)) => {
                                Some((source, OwnerKind::Text))
                            }
                            _ => None,
                        };
                        if let Some((source, from)) = conversion {
                            dest.id = self.consume_name(source, Availability::Moved, from)?.id;
                            self.emit(
                                match from {
                                    OwnerKind::Bytes => Op::IntoText { owner: dest.id },
                                    OwnerKind::Text => Op::IntoBytes { owner: dest.id },
                                },
                                stmt.span,
                            );
                            self.scopes
                                .last_mut()
                                .expect("lexical scope")
                                .insert(name.clone(), dest);
                            return Ok(());
                        }
                    }
                    if kind != Some(OwnerKind::Bytes)
                        || !mutable
                        || !matches!(&value.kind, ExprKind::GenericCall { name, type_args, args }
                            if name == "vec_empty" && type_args == &[Type::U8] && args.is_empty())
                    {
                        return Err(error(
                            value.span,
                            "expected let mut owner: Vec<u8> = vec_empty::<u8>()",
                        ));
                    }
                    if self
                        .locals
                        .iter()
                        .filter(|ty| **ty == LocalType::Owner)
                        .count()
                        >= self.owner_limit
                    {
                        return Err(error(
                            stmt.span,
                            if self.owner_limit == 1 {
                                "only one Vec<u8> declaration is supported"
                            } else {
                                "at most four distinct Vec<u8> owner declarations are supported"
                            },
                        ));
                    }
                    self.emit(Op::Empty { owner: dest.id }, stmt.span);
                } else {
                    self.rhs(dest, value)?;
                }
                self.locals.push(ty);
                self.scopes
                    .last_mut()
                    .expect("lexical scope")
                    .insert(name.clone(), dest);
            }
            StmtKind::Assign { target, value } => {
                let dest = self.direct(target)?;
                if !dest.mutable {
                    return Err(error(target.span, "cannot assign immutable binding"));
                }
                self.rhs(dest, value)?;
            }
            StmtKind::Expr(expr) => {
                let ExprKind::Call(name, args) = &expr.kind else {
                    return Err(error(
                        expr.span,
                        "only vec_drop(owner) or string_drop(owner) is supported as an expression statement",
                    ));
                };
                let (name, [arg]) = (name.as_str(), args.as_slice()) else {
                    return Err(error(expr.span, "expected vec_drop(owner)"));
                };
                let kind = match name {
                    "vec_drop" => OwnerKind::Bytes,
                    "string_drop" => OwnerKind::Text,
                    _ => {
                        return Err(error(
                            expr.span,
                            "expected vec_drop(owner) or string_drop(owner)",
                        ));
                    }
                };
                let owner = self.consume_name(arg, Availability::Dropped, kind)?.id;
                self.emit(Op::Drop { owner }, stmt.span);
            }
            StmtKind::Return(value) => {
                let operand = match (value, self.return_type) {
                    (None, None) => None,
                    (Some(expr), Some(ty)) => Some(self.scalar(expr, ty)?),
                    _ => {
                        return Err(error(
                            stmt.span,
                            "return does not match the declared scalar or unit type",
                        ));
                    }
                };
                self.terminate(Exit::Return(operand), stmt.span);
            }
            StmtKind::Match { scrutinee, arms } => {
                if matches!(&scrutinee.kind, ExprKind::Call(name, _) if name == "file_open_readonly")
                {
                    let (path, file, error) = self.try_file(scrutinee)?;
                    self.file_match(path, file, error, arms, stmt.span)?;
                } else {
                    let owner = self.try_owner(scrutinee)?;
                    self.owning_match(owner, arms, stmt.span)?;
                }
            }
            StmtKind::ForRange { .. } => self.range(stmt)?,
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let cond = self.scalar(condition, LocalType::Bool)?;
                let then_block = self.block();
                let else_block = self.block();
                self.terminate(
                    Exit::Branch {
                        condition: cond,
                        then_block,
                        else_block,
                    },
                    condition.span,
                );
                let incoming_scopes = self.scopes.clone();
                self.at = Some(then_block);
                self.scoped_body(then_body)?;
                let then_end = self.at;
                let then_scopes = std::mem::replace(&mut self.scopes, incoming_scopes);
                self.at = Some(else_block);
                self.scoped_body(else_body)?;
                let else_end = self.at;
                self.join_arms(then_end, then_scopes, else_end, stmt.span);
            }
            _ => {
                return Err(error(
                    stmt.span,
                    "unsupported statement in closed acyclic byte-buffer profile",
                ));
            }
        }
        Ok(())
    }
}

fn lower(
    program: &ast::Program,
    owner_limit: usize,
    file_profile: bool,
) -> Result<(BufferFunction, Vec<Option<Operand>>)> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    if !program.structs.is_empty()
        || !program.enums.is_empty()
        || !program.constants.is_empty()
        || program.functions.len() != 1
    {
        return Err(error(
            span,
            "byte-buffer profile requires a standalone program with only main",
        ));
    }
    let f = &program.functions[0];
    if f.name != "main"
        || !f.verified
        || f.total
        || !f.generics.is_empty()
        || !f.params.is_empty()
        || f.effects.is_empty()
        || f.effects.len() > 2
        || (f.effects.len() == 2 && f.effects[0] == f.effects[1])
        || f.decreases.is_some()
    {
        return Err(error(
            span,
            "expected #[verified] parameterless non-total main with explicit Alloc and/or Io effects",
        ));
    }
    for req in &f.requires {
        if req.kind != ExprKind::Bool(true) {
            return Err(error(
                req.span,
                "closed byte-buffer main requires absent or literal true preconditions",
            ));
        }
    }
    let return_type = if f.ret == Type::Unit {
        None
    } else {
        let ty = local_type(&f.ret, span)?;
        if matches!(ty, LocalType::Owner | LocalType::File) {
            return Err(error(span, "owner return is unsupported"));
        }
        Some(ty)
    };
    let [ensures] = f.ensures.as_slice() else {
        return Err(error(
            span,
            "exactly one explicit ensures contract required",
        ));
    };
    let mut allowed_returns = vec![];
    if let Some(ty) = return_type {
        contract(ensures, ty, &mut allowed_returns)?;
    } else if ensures.kind == ExprKind::Bool(true) {
        allowed_returns.push(None);
    } else {
        return Err(error(ensures.span, "unit return requires ensures { true }"));
    }

    let mut builder = Builder::new(return_type, owner_limit, file_profile);
    builder.body(&f.body)?;
    if builder.at.is_some() {
        return Err(error(span, "every ordinary path needs an explicit return"));
    }
    let blocks = builder
        .blocks
        .iter()
        .map(|b| Block {
            ops: b.ops.clone(),
            exit: b
                .exit
                .as_ref()
                .expect("all source paths explicitly terminated")
                .0
                .clone(),
        })
        .collect();
    let function = BufferFunction {
        locals: builder.locals,
        params: vec![],
        return_type,
        entry: 0,
        blocks,
    };
    let mut alloc = false;
    let mut io = function
        .blocks
        .iter()
        .any(|b| matches!(b.exit, Exit::TryOpenReadonly { .. }));
    for op in function.blocks.iter().flat_map(|b| &b.ops) {
        match op {
            Op::Empty { .. }
            | Op::ReserveTo { .. }
            | Op::Push { .. }
            | Op::AppendOwner { .. }
            | Op::Len { .. }
            | Op::IntoText { .. }
            | Op::IntoBytes { .. }
            | Op::Utf8Valid { .. }
            | Op::PathValid { .. }
            | Op::At { .. }
            | Op::Drop { .. } => alloc = true,
            Op::ReadStdinByte { .. }
            | Op::WriteStdoutByte { .. }
            | Op::FileReadInto { .. }
            | Op::FileClose { .. } => io = true,
            Op::Assign { .. } | Op::Eq { .. } => (),
        }
    }
    if alloc != f.effects.contains(&ast::Effect::Alloc)
        || io != f.effects.contains(&ast::Effect::Io)
    {
        return Err(error(
            span,
            "declared effects must exactly cover buffer and stdio operations",
        ));
    }
    let structural = if file_profile {
        check_file(&function)
    } else if owner_limit == 1 {
        check(&function)
    } else {
        check_multi(&function)
    };
    structural.map_err(|d| {
        let at = match d.location {
            Location::Setup => span,
            Location::Event { block, index } => builder.blocks[block].spans[index],
            Location::Terminator(block) | Location::Edge { from: block, .. } => {
                builder.blocks[block].exit.as_ref().expect("terminated").1
            }
        };
        error(at, format!("byte-buffer structural check: {:?}", d.issue))
    })?;
    Ok((function, allowed_returns))
}

/// Lower an already parsed standalone source file. This is intentionally a
/// separate route from pure MIR. Passing this structural gate is NOT proof
/// of the ensures clauses or any byte access bound. The returned literals
/// encode the exact accepted normal-return contract for a subsequent VC pass.
pub fn lower_source(
    program: &ast::Program,
) -> std::result::Result<(BufferFunction, Vec<Option<Operand>>), Vec<Diagnostic>> {
    lower(program, 1, false).map_err(|d| vec![d])
}

/// Staged source lowering for at most four distinct physical owner locals.
/// The resulting CFG still requires multi-owner proof and backend admission.
pub fn lower_source_multi(
    program: &ast::Program,
) -> std::result::Result<(BufferFunction, Vec<Option<Operand>>), Vec<Diagnostic>> {
    lower(program, MAX_OWNERS, false).map_err(|d| vec![d])
}

/// Separate staged File source route. No file proof or native admission follows
/// from structural acceptance, and the original source routes remain unchanged.
pub fn lower_source_file(
    program: &ast::Program,
) -> std::result::Result<(BufferFunction, Vec<Option<Operand>>), Vec<Diagnostic>> {
    lower(program, MAX_OWNERS, true).map_err(|d| vec![d])
}

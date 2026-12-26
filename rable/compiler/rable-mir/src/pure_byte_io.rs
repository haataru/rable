//! Distinct proof-only IR for one ordinary pure byte call within a closed
//! scalar stdio CFG. No existing byte-buffer operation acquires call semantics.
use crate::{BlockId, LocalId, Program, Ty, byte_buffer, freestanding_scalar_entry, lower};
use byte_buffer::{BufferFunction, Exit, LocalType, Op as BufferOp, Operand};
use rable_syntax::{self as ast, Diagnostic, ExprKind, Span, Stmt, StmtKind, Type};

pub const MAX_LOCALS: usize = 256;
pub const MAX_BLOCKS: usize = 256;
pub const MAX_OPS: usize = 4096;
pub const MAX_PATH_STEPS: usize = MAX_BLOCKS + MAX_OPS;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Assign {
        dest: LocalId,
        value: Operand,
    },
    Eq {
        dest: LocalId,
        left: Operand,
        right: Operand,
    },
    Read {
        byte: LocalId,
        status: LocalId,
    },
    Call {
        dest: LocalId,
        input: LocalId,
        helper: usize,
    },
    Write {
        byte: LocalId,
        success: LocalId,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub ops: Vec<Op>,
    pub exit: Exit,
}

/// All fields are private so the typed call site cannot be detached from
/// the actual ordinary graph or substituted after source lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureByteIo {
    ordinary: Program,
    helper: usize,
    locals: Vec<LocalType>,
    entry: BlockId,
    blocks: Vec<Block>,
    allowed_returns: Vec<Option<Operand>>,
}

impl PureByteIo {
    pub fn ordinary(&self) -> &Program {
        &self.ordinary
    }
    pub fn helper_index(&self) -> usize {
        self.helper
    }
    pub fn helper_name(&self) -> &str {
        &self.ordinary.functions[self.helper].name
    }
    pub fn locals(&self) -> &[LocalType] {
        &self.locals
    }
    pub fn entry(&self) -> BlockId {
        self.entry
    }
    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }
    pub fn allowed_returns(&self) -> &[Option<Operand>] {
        &self.allowed_returns
    }
}

fn error(span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}

// Use two private projections to locate the exact typed assignment emitted
// at the source call site. No generated name, guessed local number, or
// equality search alone identifies the call. The copy projection preserves
// the argument's real lexical binding and initialization checks.
fn replace_call(
    body: &mut [Stmt],
    helper: &str,
    probe: bool,
    matches: &mut usize,
) -> Result<(), Vec<Diagnostic>> {
    for stmt in body {
        match &mut stmt.kind {
            StmtKind::Let {
                mutable, ty, value, ..
            } => {
                if let ExprKind::Call(name, args) = &value.kind
                    && name == helper
                {
                    if *mutable || ty.as_ref() != Some(&Type::U8) {
                        return Err(error(
                            stmt.span,
                            "pure byte call requires an immutable explicitly typed u8 binding",
                        ));
                    }
                    let [arg] = args.as_slice() else {
                        return Err(error(
                            value.span,
                            "pure byte call takes one direct byte local",
                        ));
                    };
                    if !matches!(arg.kind, ExprKind::Var(_)) {
                        return Err(error(
                            arg.span,
                            "pure byte call takes one direct byte local",
                        ));
                    }
                    *matches += 1;
                    value.kind = if probe {
                        ExprKind::Int(0)
                    } else {
                        arg.kind.clone()
                    };
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                replace_call(then_body, helper, probe, matches)?;
                replace_call(else_body, helper, probe, matches)?;
            }
            StmtKind::Block(body) => replace_call(body, helper, probe, matches)?,
            StmtKind::Assign { .. } | StmtKind::Return(_) => (),
            _ => {
                return Err(error(
                    stmt.span,
                    "only acyclic scalar stdio statements are allowed in pure byte I/O",
                ));
            }
        }
    }
    Ok(())
}

fn projection(
    main: &ast::Function,
    helper: &str,
    probe: bool,
) -> Result<(BufferFunction, Vec<Option<Operand>>), Vec<Diagnostic>> {
    let mut main = main.clone();
    let mut matches = 0;
    replace_call(&mut main.body, helper, probe, &mut matches)?;
    if matches != 1 {
        return Err(error(
            main.span,
            "expected exactly one direct pure byte call binding",
        ));
    }
    byte_buffer::lower_source(&ast::Program {
        functions: vec![main],
        ..ast::Program::default()
    })
}

fn bind(
    f: BufferFunction,
    probe: BufferFunction,
    helper: usize,
    span: Span,
) -> Result<Vec<Block>, Vec<Diagnostic>> {
    let bad = || error(span, "cannot bind the exact typed pure byte call site");
    let unsupported = || {
        error(
            span,
            "pure byte I/O requires only scalar operations, one read and one write",
        )
    };
    if f.params != probe.params
        || f.return_type != probe.return_type
        || f.locals != probe.locals
        || f.entry != probe.entry
        || f.blocks.len() != probe.blocks.len()
    {
        return Err(bad());
    }
    let mut read = None;
    let mut call = None;
    let mut write = None;
    let mut blocks = Vec::new();
    for (a, b) in f.blocks.iter().zip(&probe.blocks) {
        if a.exit != b.exit || a.ops.len() != b.ops.len() {
            return Err(bad());
        }
        if !matches!(
            a.exit,
            Exit::Goto(_) | Exit::Branch { .. } | Exit::Return(_)
        ) {
            return Err(unsupported());
        }
        let mut ops = Vec::new();
        for (lhs, rhs) in a.ops.iter().zip(&b.ops) {
            let op = if lhs != rhs {
                let (
                    BufferOp::Assign {
                        dest,
                        value: Operand::Local(input),
                    },
                    BufferOp::Assign {
                        dest: other,
                        value: Operand::U8(0),
                    },
                ) = (lhs, rhs)
                else {
                    return Err(bad());
                };
                if dest != other
                    || dest == input
                    || f.locals[*dest] != LocalType::U8
                    || f.locals[*input] != LocalType::U8
                    || call.replace((*dest, *input)).is_some()
                {
                    return Err(bad());
                }
                Op::Call {
                    dest: *dest,
                    input: *input,
                    helper,
                }
            } else {
                match *lhs {
                    BufferOp::Assign { dest, value } => Op::Assign { dest, value },
                    BufferOp::Eq { dest, left, right } => Op::Eq { dest, left, right },
                    BufferOp::ReadStdinByte { byte, status } => {
                        if read.replace((byte, status)).is_some() {
                            return Err(unsupported());
                        }
                        Op::Read { byte, status }
                    }
                    BufferOp::WriteStdoutByte {
                        byte: Operand::Local(byte),
                        success,
                    } => {
                        if write.replace(byte).is_some() {
                            return Err(unsupported());
                        }
                        Op::Write { byte, success }
                    }
                    _ => return Err(unsupported()),
                }
            };
            ops.push(op);
        }
        blocks.push(Block {
            ops,
            exit: a.exit.clone(),
        });
    }
    let (Some((read, status)), Some((dest, input)), Some(write)) = (read, call, write) else {
        return Err(unsupported());
    };
    if input != read || dest == status || write != dest {
        return Err(error(
            span,
            "pure byte call must consume the read byte and supply the written byte",
        ));
    }
    Ok(blocks)
}

/// Lower exactly one standalone main and one ordinary pure byte helper from
/// the same parsed source. The temporary scalar projections are never
/// returned as executable MIR. Only this separate typed call graph leaves
/// the lowering procedure; source return contracts remain unchanged.
pub fn lower_source(program: &ast::Program) -> Result<PureByteIo, Vec<Diagnostic>> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    if program.functions.len() != 2
        || !program.structs.is_empty()
        || !program.enums.is_empty()
        || !program.constants.is_empty()
        || !program.scalar_only_generic_functions.is_empty()
        || program.trait_metadata != ast::TraitMetadata::default()
    {
        return Err(error(
            span,
            "pure byte I/O requires exactly two standalone functions",
        ));
    }
    let main = program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| error(span, "pure byte I/O requires main"))?;
    let helper = program
        .functions
        .iter()
        .find(|f| f.name != "main")
        .ok_or_else(|| error(span, "pure byte I/O requires one ordinary helper"))?;
    if main.effects != [ast::Effect::Io]
        || main.ret != Type::U8
        || main.is_generic()
        || !helper.effects.is_empty()
        || helper.is_generic()
        || ["io_", "vec_", "string_", "file_", "proof_", "__rable_"]
            .iter()
            .any(|prefix| helper.name.starts_with(prefix))
    {
        return Err(error(
            span,
            "pure byte I/O requires Io-only scalar main and an ordinary nongeneric helper",
        ));
    }

    let ordinary = lower(&ast::Program {
        functions: vec![helper.clone()],
        ..ast::Program::default()
    })?;
    let selected = freestanding_scalar_entry(&ordinary, &helper.name)
        .map_err(|why| error(helper.span, why))?;
    if selected.params.len() != 1
        || selected.ret != Ty::U8
        || selected.locals[selected.params[0]].ty != Ty::U8
    {
        return Err(error(
            helper.span,
            "pure byte helper must have exact u8 -> u8 signature",
        ));
    }
    let index = ordinary
        .functions
        .iter()
        .position(|f| f.name == helper.name)
        .ok_or_else(|| error(helper.span, "missing lowered pure helper"))?;
    let (f, allowed_returns) = projection(main, &helper.name, false)?;
    let (probe, probe_returns) = projection(main, &helper.name, true)?;
    if allowed_returns != probe_returns
        || f.locals.len() > MAX_LOCALS
        || f.blocks.len() > MAX_BLOCKS
        || f.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > MAX_OPS
        || f.locals
            .iter()
            .any(|t| !matches!(t, LocalType::U8 | LocalType::U64 | LocalType::Bool))
    {
        return Err(error(
            main.span,
            "pure byte I/O is outside the bounded scalar profile",
        ));
    }
    let locals = f.locals.clone();
    let entry = f.entry;
    let blocks = bind(f, probe, index, main.span)?;
    Ok(PureByteIo {
        ordinary,
        helper: index,
        locals,
        entry,
        blocks,
        allowed_returns,
    })
}

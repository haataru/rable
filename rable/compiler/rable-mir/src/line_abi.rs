//! A compiler-owned, pure ordinary scalar-ABI preparation for the exact
//! symbolic line continuation. Nothing here introduces a native I/O effect.
use crate::{
    BasicBlock, BinOp, Expr, ExprKind, Function, Local, LocalId, Place, Program, Statement,
    Terminator, Ty, UnOp, pure_line_io::PureLineIo,
};

const CONTINUATION: &str = "__rable_line_abi_continuation";
const ENTRY: &str = "main";
const WORD_TYPES: [Ty; 4] = [Ty::U64, Ty::U64, Ty::U64, Ty::U8];

/// The graph is deterministically constructed from the exact immutable plan.
/// No caller-supplied entry name or replacement graph enters this boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineAbiPlan {
    source: PureLineIo,
    graph: Program,
    continuation: usize,
    entry: usize,
}

impl LineAbiPlan {
    pub fn source(&self) -> &PureLineIo {
        &self.source
    }
    pub fn graph(&self) -> &Program {
        &self.graph
    }
    pub fn entry_index(&self) -> usize {
        self.entry
    }
    pub fn continuation_index(&self) -> usize {
        self.continuation
    }

    /// Check the whole graph and both indices against its deterministic
    /// compiler-owned construction, then invoke the existing scalar ABI gate.
    pub fn checked_entry(&self) -> Result<&Function, String> {
        let (expected, continuation, entry) = transform(&self.source)?;
        if self.graph != expected || self.continuation != continuation || self.entry != entry {
            return Err("line ABI graph is not bound to the exact source transformation".into());
        }
        let selected = crate::freestanding_scalar_entry(&self.graph, ENTRY)?;
        if self.graph.functions.get(self.entry) != Some(selected) {
            return Err("line ABI entry identity mismatch".into());
        }
        Ok(selected)
    }
}

fn local(ty: Ty, id: LocalId) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}

fn num(n: u64) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(n.into()),
    }
}

fn result() -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Result,
    }
}

fn bool_bin(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(left), Box::new(right)),
    }
}

fn not(e: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Unary(UnOp::Not, Box::new(e)),
    }
}

pub(crate) fn conjunction(predicates: &[Expr]) -> Result<Expr, String> {
    if predicates.is_empty() || predicates.iter().any(|e| e.ty != Ty::Bool) {
        return Err("missing or invalid generated line domain".into());
    }
    predicates
        .iter()
        .cloned()
        .reduce(|a, b| bool_bin(BinOp::And, a, b))
        .ok_or("missing line domain".into())
}

/// Remap only the existing generated predicate language. Its leaves must
/// refer to typed original parameters or literals, never a body local or
/// a caller-supplied expression.
fn remap_domain(e: &Expr, from: &[LocalId], to: &[LocalId]) -> Result<Expr, String> {
    let kind = match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) => e.kind.clone(),
        ExprKind::Local(id) => {
            let at = from
                .iter()
                .position(|old| old == id)
                .ok_or("line domain refers to non-parameter local")?;
            if WORD_TYPES[at] != e.ty {
                return Err("line domain parameter type mismatch".into());
            }
            ExprKind::Local(to[at])
        }
        ExprKind::Binary(op, a, b)
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Le | BinOp::Gt | BinOp::Or | BinOp::And
            ) =>
        {
            ExprKind::Binary(
                *op,
                Box::new(remap_domain(a, from, to)?),
                Box::new(remap_domain(b, from, to)?),
            )
        }
        _ => return Err("unsupported generated line domain expression".into()),
    };
    Ok(Expr {
        ty: e.ty.clone(),
        kind,
    })
}

pub(crate) fn remap_requires(source: &Function, params: &[LocalId]) -> Result<Vec<Expr>, String> {
    source
        .requires
        .iter()
        .map(|e| remap_domain(e, &source.params, params))
        .collect()
}

fn block(statements: Vec<Statement>, terminator: Terminator) -> BasicBlock {
    BasicBlock {
        statements,
        terminator,
        invariants: vec![],
        decreases: None,
    }
}

fn normalize(source: &Function) -> Result<Function, String> {
    if source.params.len() != WORD_TYPES.len()
        || source.ret != Ty::U64
        || !source.verified
        || !source.total
        || source.entry >= source.blocks.len()
    {
        return Err("invalid source continuation signature".into());
    }
    let mut normalized = source.clone();
    normalized.name = CONTINUATION.into();
    let mut copies = Vec::new();
    for (at, (&id, ty)) in source.params.iter().zip(WORD_TYPES.iter()).enumerate() {
        let original = source.locals.get(id).ok_or("invalid original parameter")?;
        if original.ty != *ty || original.mutable != (at < 3) || source.params[..at].contains(&id) {
            return Err("invalid original parameter shape".into());
        }
        // Keep the already immutable kind ID, including any old(kind)
        // references. Mutable source slots become ordinary initialized locals.
        if original.mutable {
            let fresh = normalized.locals.len();
            normalized.locals.push(Local {
                name: format!("$line_abi_arg_{fresh}"),
                ty: ty.clone(),
                mutable: false,
            });
            normalized.params[at] = fresh;
            copies.push(Statement::Assign {
                place: Place::Local(id),
                value: local(ty.clone(), fresh),
            });
        }
    }
    normalized.requires = remap_requires(source, &normalized.params)?;
    normalized.entry = normalized.blocks.len();
    normalized
        .blocks
        .push(block(copies, Terminator::Goto(source.entry)));
    // Exact original body blocks, locals, check IDs, return contract and
    // canonical helper calls are untouched. Only the private identity,
    // param IDs, generated preconditions and one entry prologue change.
    Ok(normalized)
}

// The native ordinary MIR backend requires short-circuit logical
// operations to be explicit CFG. Derive this acyclic branch graph from
// the exact same predicate used in the wrapper's checked postconditions.
pub(crate) fn domain_branch(
    e: &Expr,
    yes: usize,
    no: usize,
    blocks: &mut Vec<BasicBlock>,
) -> usize {
    match &e.kind {
        ExprKind::Binary(BinOp::And, left, right) => {
            let rhs = domain_branch(right, yes, no, blocks);
            domain_branch(left, rhs, no, blocks)
        }
        ExprKind::Binary(BinOp::Or, left, right) => {
            let rhs = domain_branch(right, yes, no, blocks);
            domain_branch(left, yes, rhs, blocks)
        }
        _ => {
            let index = blocks.len();
            blocks.push(block(
                vec![],
                Terminator::Branch {
                    condition: e.clone(),
                    then_block: yes,
                    else_block: no,
                },
            ));
            index
        }
    }
}

fn wrapper(source: &Function) -> Result<Function, String> {
    let params = vec![0, 1, 2, 3, 4];
    let mut locals: Vec<_> = WORD_TYPES
        .iter()
        .enumerate()
        .map(|(i, ty)| Local {
            name: format!("$line_word_{i}"),
            ty: ty.clone(),
            mutable: false,
        })
        .collect();
    locals.push(Local {
        name: "$inspect_domain".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    locals.push(Local {
        name: "$line_value".into(),
        ty: Ty::U64,
        mutable: false,
    });
    let domain = conjunction(&remap_requires(source, &params[..4])?)?;
    let inspect = local(Ty::Bool, 4);
    let valid_query = bool_bin(
        BinOp::Eq,
        bool_bin(BinOp::Eq, result(), num(1)),
        domain.clone(),
    );
    let mut ensures = vec![
        // Query mode communicates validity separately from the value word.
        bool_bin(BinOp::Or, not(inspect.clone()), valid_query),
        bool_bin(
            BinOp::Or,
            not(inspect.clone()),
            bool_bin(BinOp::Le, result(), num(1)),
        ),
        // Invalid domain never calls the continuation. Its fallback data
        // word is not a validity indicator, even when valid data is zero.
        bool_bin(
            BinOp::Or,
            domain.clone(),
            bool_bin(BinOp::Eq, result(), num(0)),
        ),
    ];
    // Original root postconditions are result-only scalar expressions by
    // construction. Preserve them in the valid value-query branch.
    for post in &source.ensures {
        ensures.push(bool_bin(
            BinOp::Or,
            bool_bin(BinOp::Or, inspect.clone(), not(domain.clone())),
            post.clone(),
        ));
    }
    let args = WORD_TYPES
        .iter()
        .enumerate()
        .map(|(i, ty)| local(ty.clone(), i))
        .collect();
    let mut blocks = vec![
        block(
            vec![],
            Terminator::Branch {
                condition: inspect,
                then_block: 2,
                else_block: 3,
            },
        ),
        block(vec![], Terminator::Return(num(0))),
        block(vec![], Terminator::Return(num(1))),
        block(
            vec![Statement::Call {
                dest: 5,
                function: CONTINUATION.into(),
                args,
            }],
            Terminator::Return(local(Ty::U64, 5)),
        ),
    ];
    let entry = domain_branch(&domain, 0, 1, &mut blocks);
    Ok(Function {
        name: ENTRY.into(),
        locals,
        params,
        ret: Ty::U64,
        entry,
        blocks,
        requires: vec![],
        ensures,
        total: true,
        verified: true,
    })
}

fn transform(plan: &PureLineIo) -> Result<(Program, usize, usize), String> {
    let graph = plan.projection();
    if graph.functions.iter().any(|f| f.name == CONTINUATION) {
        return Err("reserved compiler-owned line ABI continuation identity".into());
    }
    let mut roots = graph
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == ENTRY);
    let (continuation, source) = roots.next().ok_or("missing source continuation")?;
    if roots.next().is_some() {
        return Err("ambiguous source continuation".into());
    }
    let mut normalized = graph.clone();
    normalized.functions[continuation] = normalize(source)?;
    let entry = normalized.functions.len();
    normalized.functions.push(wrapper(source)?);
    Ok((normalized, continuation, entry))
}

pub fn prepare(source: &PureLineIo) -> Result<LineAbiPlan, String> {
    let (graph, continuation, entry) = transform(source)?;
    let plan = LineAbiPlan {
        source: source.clone(),
        graph,
        continuation,
        entry,
    };
    plan.checked_entry()?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RawModuleUnit;

    fn example() -> PureLineIo {
        let source = r#"
          #[verified] fn main()->u64 effects [Io] ensures{true} {
              let mut a:u64=0;
              let mut b:u64=0;
              let mut c:u64=0;
              let k:u8=io_read_line16(&mut a,&mut b,&mut c);
              if k==3 { c=17; }
              return c;
          }
        "#;
        crate::pure_line_io::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }])
        .unwrap()
    }

    #[test]
    fn exact_original_body_and_fresh_scalar_parameters_are_bound() {
        let source = example();
        let original = &source.projection().functions[0];
        let plan = prepare(&source).unwrap();
        let continuation = &plan.graph().functions[plan.continuation_index()];
        assert_eq!(
            &continuation.blocks[..original.blocks.len()],
            original.blocks
        );
        assert_eq!(
            &continuation.locals[..original.locals.len()],
            original.locals
        );
        assert_eq!(continuation.ensures, original.ensures);
        for i in 0..3 {
            assert_ne!(continuation.params[i], original.params[i]);
            assert!(!continuation.locals[continuation.params[i]].mutable);
        }
        assert_eq!(continuation.params[3], original.params[3]);
        assert_eq!(continuation.blocks[continuation.entry].statements.len(), 3);
        assert_eq!(
            continuation.blocks[continuation.entry].terminator,
            Terminator::Goto(original.entry)
        );
        assert!(plan.checked_entry().unwrap().requires.is_empty());

        let mut wrong = plan.clone();
        let entry = wrong.entry;
        wrong.graph.functions[entry].blocks[0].terminator = Terminator::Goto(4);
        assert!(wrong.checked_entry().is_err());
        let mut wrong = plan.clone();
        wrong.graph.functions[wrong.continuation].blocks[continuation.entry]
            .statements
            .clear();
        assert!(wrong.checked_entry().is_err());
        let mut wrong = plan;
        wrong.entry = wrong.continuation;
        assert!(wrong.checked_entry().is_err());
    }
}

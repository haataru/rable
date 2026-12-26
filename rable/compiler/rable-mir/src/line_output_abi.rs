//! Bind a pure, compiler-owned scalar transport to the exact field graph.
//! The existing scalar ABI is sufficient; no external effects are involved.
use crate::{
    BasicBlock, BinOp, Expr, ExprKind, Function, Local, Program, Statement, Terminator, Ty, UnOp,
    line_abi::{conjunction, domain_branch},
    line_output_fields::LineOutputFields,
};

const ENTRY: &str = "main";
const TYPES: [Ty; 5] = [Ty::U64, Ty::U64, Ty::U64, Ty::U8, Ty::U8];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineOutputAbiPlan {
    source: LineOutputFields,
    graph: Program,
    entry: usize,
}

impl LineOutputAbiPlan {
    pub fn source(&self) -> &LineOutputFields {
        &self.source
    }
    pub fn graph(&self) -> &Program {
        &self.graph
    }

    pub fn checked_entry(&self) -> Result<&Function, String> {
        let (graph, entry) = transform(&self.source)?;
        if self.graph != graph || self.entry != entry {
            return Err("line output ABI graph is not bound to the exact field projection".into());
        }
        let selected = crate::freestanding_scalar_entry(&self.graph, ENTRY)?;
        if self.graph.functions.get(self.entry) != Some(selected) {
            return Err("line output ABI entry identity mismatch".into());
        }
        Ok(selected)
    }
}

fn local(ty: Ty, id: usize) -> Expr {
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

fn pred(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}

fn not(e: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Unary(UnOp::Not, Box::new(e)),
    }
}

fn block(statements: Vec<Statement>, terminator: Terminator) -> BasicBlock {
    BasicBlock {
        statements,
        terminator,
        invariants: vec![],
        decreases: None,
    }
}

fn wrapper(source: &Function) -> Result<Function, String> {
    // The existing private field projection is deterministically checked
    // before this call, and uses exactly these parameter IDs. Preserve those
    // IDs and types. Its complete generated domain and postconditions refer
    // only to these params and the result; no source operand is remapped.
    if source.params != [0, 1, 2, 3, 4]
        || source.ret != Ty::U64
        || !source.total
        || !source.verified
        || !source.params.iter().zip(TYPES.iter()).all(|(&id, ty)| {
            source
                .locals
                .get(id)
                .is_some_and(|l| l.ty == *ty && !l.mutable)
        })
    {
        return Err("unexpected exact line output field signature".into());
    }
    let params = vec![0, 1, 2, 3, 4, 5];
    let mut locals: Vec<_> = TYPES
        .iter()
        .enumerate()
        .map(|(i, ty)| Local {
            name: format!("$line_output_abi_word_{i}"),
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
        name: "$line_output_field".into(),
        ty: Ty::U64,
        mutable: false,
    });
    let domain = conjunction(&source.requires)?;
    let inspect = local(Ty::Bool, 5);
    let valid_query = pred(BinOp::Eq, pred(BinOp::Eq, result(), num(1)), domain.clone());
    let mut ensures = vec![
        pred(BinOp::Or, not(inspect.clone()), valid_query),
        pred(
            BinOp::Or,
            not(inspect.clone()),
            pred(BinOp::Le, result(), num(1)),
        ),
        // Invalid tuples never reach the pure field call; the fallback zero
        // is not a validity marker. Only inspection reports validity.
        pred(BinOp::Or, domain.clone(), pred(BinOp::Eq, result(), num(0))),
    ];
    // The field projection already proves its conditional extent/status
    // obligations. Re-establish them on this exact valid value branch.
    for post in &source.ensures {
        ensures.push(pred(
            BinOp::Or,
            pred(BinOp::Or, inspect.clone(), not(domain.clone())),
            post.clone(),
        ));
    }
    let args = TYPES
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
                dest: 6,
                function: source.name.clone(),
                args,
            }],
            Terminator::Return(local(Ty::U64, 6)),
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

fn transform(source: &LineOutputFields) -> Result<(Program, usize), String> {
    let checked = source.checked_entry()?;
    let mut graph = source.graph().clone();
    if graph.functions.iter().any(|f| f.name == ENTRY) {
        return Err("reserved compiler-owned line output ABI entry identity".into());
    }
    let entry = graph.functions.len();
    graph.functions.push(wrapper(checked)?);
    Ok((graph, entry))
}

pub fn prepare(source: &LineOutputFields) -> Result<LineOutputAbiPlan, String> {
    let (graph, entry) = transform(source)?;
    let plan = LineOutputAbiPlan {
        source: source.clone(),
        graph,
        entry,
    };
    plan.checked_entry()?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RawModuleUnit;

    #[test]
    fn exact_private_graph_and_wrapper_are_bound() {
        let source = crate::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(
                r#"
                struct Output {lo:u64, hi:u64, used:u64, status:u8}
                #[verified] fn main()->Output effects[Io] ensures{true} {
                    let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
                    let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                    return new Output {lo:a, hi:b, used:c, status:k};
                }
            "#,
            )
            .unwrap(),
        }])
        .unwrap();
        let fields = crate::line_output_fields::prepare(&source).unwrap();
        let plan = prepare(&fields).unwrap();
        assert_eq!(
            &plan.graph.functions[..plan.entry],
            fields.graph().functions
        );
        assert!(plan.checked_entry().unwrap().requires.is_empty());
        // A changed leaf, altered selected callee, dropped proof obligation
        // or wrong index cannot become a bound ordinary ABI graph.
        let mut wrong = plan.clone();
        let entry = wrong.graph.functions[wrong.entry].entry;
        wrong.graph.functions[wrong.entry].blocks[entry].terminator = Terminator::Goto(0);
        assert!(wrong.checked_entry().is_err());
        let mut wrong = plan.clone();
        wrong.graph.functions[wrong.entry].blocks[3]
            .statements
            .clear();
        assert!(wrong.checked_entry().is_err());
        let mut wrong = plan.clone();
        wrong.graph.functions[wrong.entry].ensures.pop();
        assert!(wrong.checked_entry().is_err());
        let mut wrong = plan;
        wrong.entry = source.entry_index();
        assert!(wrong.checked_entry().is_err());
    }
}

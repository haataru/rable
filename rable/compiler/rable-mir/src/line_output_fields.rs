//! Pure compiler-generated field selector over the exact aggregate graph.
//! No ABI, machine code, effect or executable admission is implied.
use crate::{
    BasicBlock, BinOp, Expr, ExprKind, Function, Local, Program, Statement, Terminator, Ty, UnOp,
    pure_line_output::PureLineOutput,
};

const ENTRY: &str = "__rable_module_line_output_field";
const WORD_TYPES: [Ty; 4] = [Ty::U64, Ty::U64, Ty::U64, Ty::U8];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineOutputFields {
    source: PureLineOutput,
    graph: Program,
    entry: usize,
}

impl LineOutputFields {
    pub fn graph(&self) -> &Program {
        &self.graph
    }

    pub fn checked_entry(&self) -> Result<&Function, String> {
        let (graph, entry) = transform(&self.source)?;
        if self.graph != graph || self.entry != entry {
            return Err("line field graph is not the exact generated projection".into());
        }
        Ok(&self.graph.functions[entry])
    }
}

/// Fixed mathematical field order. An outside name or graph never selects
/// the continuation: only the compiler-owned numeric selector is accepted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum LineOutputField {
    Lo = 0,
    Hi = 1,
    Used = 2,
    Status = 3,
}

impl LineOutputField {
    pub const ALL: [Self; 4] = [Self::Lo, Self::Hi, Self::Used, Self::Status];

    pub fn code(self) -> u8 {
        self as u8
    }
}

fn local(ty: Ty, id: usize) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}

fn num(ty: Ty, n: u64) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Int(n.into()),
    }
}

fn predicate(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}

fn selector_is(field: LineOutputField) -> Expr {
    predicate(
        BinOp::Eq,
        local(Ty::U8, 4),
        num(Ty::U8, u64::from(field.code())),
    )
}

fn bound(field: LineOutputField, maximum: u64) -> Expr {
    let not_selected = Expr {
        ty: Ty::Bool,
        kind: ExprKind::Unary(UnOp::Not, Box::new(selector_is(field))),
    };
    predicate(
        BinOp::Or,
        not_selected,
        predicate(
            BinOp::Le,
            Expr {
                ty: Ty::U64,
                kind: ExprKind::Result,
            },
            num(Ty::U64, maximum),
        ),
    )
}

fn block(statements: Vec<Statement>, terminator: Terminator) -> BasicBlock {
    BasicBlock {
        statements,
        terminator,
        invariants: vec![],
        decreases: None,
    }
}

fn selected_field(record: &Ty, index: usize) -> Expr {
    let field = Expr {
        ty: if index == 3 { Ty::U8 } else { Ty::U64 },
        kind: ExprKind::Field(Box::new(local(record.clone(), 5)), index),
    };
    if index == 3 {
        Expr {
            ty: Ty::U64,
            kind: ExprKind::Cast(Box::new(field)),
        }
    } else {
        field
    }
}

fn wrapper(source: &Function) -> Result<Function, String> {
    let mut locals: Vec<_> = WORD_TYPES
        .iter()
        .enumerate()
        .map(|(i, ty)| Local {
            name: format!("$line_field_word_{i}"),
            ty: ty.clone(),
            mutable: false,
        })
        .collect();
    locals.push(Local {
        name: "$line_field_selector".into(),
        ty: Ty::U8,
        mutable: false,
    });
    locals.push(Local {
        name: "$line_field_record".into(),
        ty: source.ret.clone(),
        mutable: false,
    });
    let params = vec![0, 1, 2, 3, 4];
    // This is the original completed-read domain, not a new liberal domain.
    let mut requires = crate::line_abi::remap_requires(source, &params[..4])?;
    requires.push(predicate(BinOp::Le, local(Ty::U8, 4), num(Ty::U8, 3)));
    let args = WORD_TYPES
        .iter()
        .enumerate()
        .map(|(i, ty)| local(ty.clone(), i))
        .collect();
    let mut blocks = vec![block(
        vec![Statement::Call {
            dest: 5,
            function: source.name.clone(),
            args,
        }],
        Terminator::Goto(1),
    )];
    for field in [
        LineOutputField::Lo,
        LineOutputField::Hi,
        LineOutputField::Used,
    ] {
        let index = usize::from(field.code());
        blocks.push(block(
            vec![],
            Terminator::Branch {
                condition: selector_is(field),
                then_block: 4 + index,
                else_block: if index == 2 { 7 } else { 2 + index },
            },
        ));
    }
    for field in LineOutputField::ALL {
        blocks.push(block(
            vec![],
            Terminator::Return(selected_field(&source.ret, usize::from(field.code()))),
        ));
    }
    // Only the last branch is implicit, justified by the checked selector
    // domain 0..=3. Status is widened losslessly to avoid a second result type.
    // The usual verifier checks the original call precondition, initialization,
    // fields, and the range contracts below on the actual generated CFG.
    Ok(Function {
        name: ENTRY.into(),
        locals,
        params,
        ret: Ty::U64,
        entry: 0,
        blocks,
        requires,
        ensures: vec![
            bound(LineOutputField::Used, 16),
            bound(LineOutputField::Status, 255),
        ],
        total: true,
        verified: true,
    })
}

fn transform(source: &PureLineOutput) -> Result<(Program, usize), String> {
    let f = source.checked_entry()?;
    let mut graph = source.projection().clone();
    if graph.functions.iter().any(|f| f.name == ENTRY) {
        return Err("reserved line field projection identity".into());
    }
    let entry = graph.functions.len();
    // Exact aggregate graph is left untouched. The only new function calls
    // its canonical entry once and selects a typed field directly.
    graph.functions.push(wrapper(f)?);
    Ok((graph, entry))
}

pub fn prepare(source: &PureLineOutput) -> Result<LineOutputFields, String> {
    let (graph, entry) = transform(source)?;
    let fields = LineOutputFields {
        source: source.clone(),
        graph,
        entry,
    };
    fields.checked_entry()?;
    Ok(fields)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RawModuleUnit;

    #[test]
    fn exact_graph_and_field_identity_are_bound() {
        let source = crate::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(
                r#"
                struct Output { lo:u64, hi:u64, used:u64, status:u8 }
                #[verified] fn main()->Output effects [Io] ensures{true} {
                    let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
                    let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                    return new Output {lo:a, hi:b, used:c, status:k};
                }
            "#,
            )
            .unwrap(),
        }])
        .unwrap();
        let fields = prepare(&source).unwrap();
        assert_eq!(
            &fields.graph.functions[..fields.entry],
            source.projection().functions
        );
        let mut wrong = fields.clone();
        wrong.graph.functions[wrong.entry].blocks[4].terminator =
            Terminator::Return(num(Ty::U64, 0));
        assert!(wrong.checked_entry().is_err());
        let mut wrong = fields.clone();
        wrong.graph.functions[wrong.entry].requires.pop();
        assert!(wrong.checked_entry().is_err());
        let mut wrong = fields.clone();
        wrong.entry = source.entry_index();
        assert!(wrong.checked_entry().is_err());
        let mut wrong = fields;
        wrong.graph.functions[source.entry_index()].ensures.clear();
        assert!(wrong.checked_entry().is_err());
    }
}

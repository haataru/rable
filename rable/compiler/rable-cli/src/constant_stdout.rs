//! One closed literal byte call folded only after ordinary verification.
//!
//! This is an explicit frontend optimization for a write-only effect program,
//! NOT a native call or a general composition of the two MIR profiles. All
//! native admission still goes through the unchanged closed-effect checker.
use rable_logic::{Finding, Report, Verdict, verify};
use rable_mir::{BasicBlock, BinOp, Expr, ExprKind, Function, Local, Statement, Terminator, Ty};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{self as ast, Effect, Type};

const WITNESS: &str = "__rable_literal_stdout_result";
const FUEL: u64 = 100_000;

#[derive(Clone, Debug)]
pub(crate) struct FoldInfo {
    pub(crate) helper: String,
    pub(crate) input: u8,
    pub(crate) result: u8,
}

pub(crate) struct Prepared {
    pub(crate) program: ast::Program,
    pub(crate) fold: FoldInfo,
}

pub(crate) enum FoldFailure {
    Unsupported(&'static str),
    Diagnostics(Vec<ast::Diagnostic>),
    Proof(Report),
}

fn unknown(function: &str, obligation: &str) -> FoldFailure {
    FoldFailure::Proof(Report {
        verified: None,
        findings: vec![Finding {
            function: function.to_owned(),
            obligation: obligation.to_owned(),
            verdict: Verdict::Unknown,
            counterexample: vec![],
        }],
    })
}

fn proved(report: &Report, functions: &[&str]) -> bool {
    report.verified.is_some()
        && !report.findings.is_empty()
        && report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        && functions.iter().all(|name| {
            report
                .findings
                .iter()
                .any(|f| f.function == *name && f.verdict == Verdict::Proved)
        })
}

fn rejected(mut report: Report) -> FoldFailure {
    // No intermediate ordinary admission is ever returned by this route.
    report.verified = None;
    FoldFailure::Proof(report)
}

fn witness(helper: &str, input: u8, value: u8) -> Function {
    let literal = |n: u8| Expr {
        ty: Ty::U8,
        kind: ExprKind::Int(i128::from(n)),
    };
    Function {
        name: WITNESS.into(),
        locals: vec![Local {
            name: "byte".into(),
            ty: Ty::U8,
            mutable: true,
        }],
        params: vec![],
        ret: Ty::U8,
        entry: 0,
        blocks: vec![BasicBlock {
            statements: vec![Statement::Call {
                dest: 0,
                function: helper.to_owned(),
                args: vec![literal(input)],
            }],
            terminator: Terminator::Return(Expr {
                ty: Ty::U8,
                kind: ExprKind::Local(0),
            }),
            invariants: vec![],
            decreases: None,
        }],
        requires: vec![],
        ensures: vec![Expr {
            ty: Ty::Bool,
            kind: ExprKind::Binary(
                BinOp::Eq,
                Box::new(Expr {
                    ty: Ty::U8,
                    kind: ExprKind::Result,
                }),
                Box::new(literal(value)),
            ),
        }],
        total: true,
        verified: true,
    }
}

/// Work only from the actual parsed source snapshot. The value observed
/// in the independent ordinary MIR evaluator is merely a candidate for
/// a subsequent ordinary proof of the concrete literal call.
pub(crate) fn prepare(program: &ast::Program) -> Result<Prepared, FoldFailure> {
    let bad = FoldFailure::Unsupported;
    if program.functions.len() != 2
        || !program.structs.is_empty()
        || !program.enums.is_empty()
        || !program.constants.is_empty()
        || !program.scalar_only_generic_functions.is_empty()
        || program.trait_metadata != ast::TraitMetadata::default()
    {
        return Err(bad(
            "literal stdout requires exactly main and one ordinary scalar helper, without other declarations",
        ));
    }
    let Some(main) = program.functions.iter().find(|f| f.name == "main") else {
        return Err(bad("literal stdout requires main"));
    };
    let Some(helper) = program.functions.iter().find(|f| f.name != "main") else {
        return Err(bad("literal stdout requires one ordinary helper"));
    };
    if main.effects != [Effect::Io] {
        return Err(bad("literal stdout requires main effects [Io] only"));
    }
    // A user helper may not collide with any of the separate effect
    // intrinsics, even after its declaration is removed.
    if ["io_", "vec_", "string_", "file_", "proof_", "__rable_"]
        .into_iter()
        .any(|prefix| helper.name.starts_with(prefix))
    {
        return Err(bad(
            "literal stdout helper cannot use an intrinsic or compiler-reserved prefix",
        ));
    }
    if !helper.effects.is_empty() || helper.is_generic() {
        return Err(bad(
            "literal stdout helper must be an ordinary non-generic pure function",
        ));
    }
    let Some(first) = main.body.first() else {
        return Err(bad("literal stdout requires a first byte declaration"));
    };
    let ast::StmtKind::Let {
        mutable: false,
        ty: Some(Type::U8),
        value,
        ..
    } = &first.kind
    else {
        return Err(bad(
            "literal stdout requires first statement let byte:u8 = helper(literal)",
        ));
    };
    let ast::ExprKind::Call(name, args) = &value.kind else {
        return Err(bad("literal stdout requires a direct ordinary helper call"));
    };
    let [argument] = args.as_slice() else {
        return Err(bad(
            "literal stdout requires exactly one literal byte argument",
        ));
    };
    let ast::ExprKind::Int(n) = argument.kind else {
        return Err(bad(
            "literal stdout only supports a literal byte, not dynamic inputs",
        ));
    };
    let input = u8::try_from(n).map_err(|_| bad("literal stdout argument must fit u8"))?;
    if *name != helper.name {
        return Err(bad("literal stdout requires the selected ordinary helper"));
    }

    let pure = ast::Program {
        functions: vec![helper.clone()],
        ..ast::Program::default()
    };
    let mir = rable_mir::lower(&pure).map_err(FoldFailure::Diagnostics)?;
    let entry = rable_mir::freestanding_scalar_entry(&mir, &helper.name)
        .map_err(|_| bad("literal stdout helper must be explicitly verified and total, with immutable scalar arguments and no nontrivial preconditions"))?;
    if entry.ret != Ty::U8 || entry.params.len() != 1 || entry.locals[entry.params[0]].ty != Ty::U8
    {
        return Err(bad(
            "literal stdout helper must have exact u8 -> u8 signature",
        ));
    }
    let ordinary = verify(&mir);
    if !proved(&ordinary, &[&helper.name]) {
        return Err(rejected(ordinary));
    }
    let exact = ordinary.verified.expect("complete ordinary proof");
    let Outcome::Returned(Value::U8(result)) =
        execute(exact.program(), &helper.name, &[Value::U8(input)], FUEL)
    else {
        return Err(unknown(
            &helper.name,
            "literal stdout candidate evaluation was inconclusive",
        ));
    };
    let mut composed = exact.program().clone();
    composed
        .functions
        .push(witness(&helper.name, input, result));
    let proof = verify(&composed);
    if !proved(&proof, &[&helper.name, WITNESS]) {
        return Err(rejected(proof));
    }

    // Ordinary proof was about precisely this helper and byte; now replace
    // just the selected call, with its source span retained. The whole
    // remaining main still has to pass the unchanged effect profile.
    let mut transformed = main.clone();
    let ast::StmtKind::Let { value, .. } = &mut transformed.body[0].kind else {
        unreachable!("checked first statement")
    };
    value.kind = ast::ExprKind::Int(i128::from(result));
    Ok(Prepared {
        program: ast::Program {
            functions: vec![transformed],
            ..ast::Program::default()
        },
        fold: FoldInfo {
            helper: helper.name.clone(),
            input,
            result,
        },
    })
}

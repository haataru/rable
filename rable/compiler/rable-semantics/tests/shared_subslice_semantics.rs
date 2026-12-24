//! Independent concrete regression oracle for call-scoped immutable
//! subslices of a dynamic shared parameter.
use rable_mir::{BasicBlock, Expr, ExprKind, Local, Place, Program, Statement, Terminator, Ty};
use rable_semantics::{Outcome, Value, execute};

fn lower(source: &str) -> Program {
    let ast = rable_syntax::parse(source).expect("fixture syntax");
    rable_mir::lower(&ast).expect("fixture MIR")
}

const SOURCE: &str = r#"
#[verified] #[total]
fn slice_len(r: &[i64]) -> u64 {
    return (*r).len();
}

#[verified] #[total]
fn slice_at(r: &[i64], i: u64) -> i64
    requires { i < (*r).len() }
{
    return (*r)[i];
}

#[verified] #[total]
fn window_len(r: &[i64], lo: u64, hi: u64) -> u64
    requires { lo <= hi && hi <= (*r).len() }
{
    return slice_len(&(*r)[lo..hi]);
}

#[verified] #[total]
fn window_at(r: &[i64], lo: u64, hi: u64, i: u64) -> i64
    requires { lo <= hi && hi <= (*r).len() }
    requires { i < hi - lo }
{
    return slice_at(&(*r)[lo..hi], i);
}

#[verified] #[total]
fn composed(r: &[i64], lo: u64, hi: u64, a: u64, b: u64, i: u64) -> i64
    requires { lo <= hi && hi <= (*r).len() }
    requires { a <= b && b <= hi - lo }
    requires { i < b - a }
{
    return window_at(&(*r)[lo..hi], a, b, i);
}

#[verified] #[total]
fn two(a: &[i64], b: &[i64]) -> [i64; 2]
    requires { (*a).len() > 0 && (*b).len() > 0 }
{
    return [(*a)[0], (*b)[0]];
}

#[verified] #[total]
fn overlap(r: &[i64], lo: u64, hi: u64, u: u64, v: u64) -> [i64; 3]
    requires { lo < hi && hi <= (*r).len() }
    requires { u < v && v <= (*r).len() }
{
    let pair: [i64; 2] = two(&(*r)[lo..hi], &(*r)[u..v]);
    return [pair[0], pair[1], (*r)[0]];
}

#[verified]
fn main() -> i64 {
    let a: [i64; 7] = [900, 901, 5, 11, 99, -7, 902];
    return composed(&a[2..6], 1, 4, 1, 2, 0);
}
"#;

fn slice(values: &[i64]) -> Value {
    Value::SharedSlice(values.iter().copied().map(Value::I64).collect())
}
fn call(p: &Program, name: &str, values: &[i64], args: &[u64]) -> Outcome {
    let mut inputs = vec![slice(values)];
    inputs.extend(args.iter().copied().map(Value::U64));
    execute(p, name, &inputs, 5000)
}

#[test]
fn legal_relative_windows_and_empty_end_match_exact_active_sequence() {
    let p = lower(SOURCE);
    for n in [0usize, 1, 2, 7, 32, 63, 64] {
        let values: Vec<_> = (0..n).map(|i| i as i64 * 37 - 301).collect();
        for lo in 0..=n {
            for hi in lo..=n {
                let child = &values[lo..hi];
                assert_eq!(
                    call(&p, "window_len", &values, &[lo as u64, hi as u64]),
                    Outcome::Returned(Value::U64(child.len() as u64)),
                );
                if !child.is_empty() {
                    for i in [0, child.len() - 1] {
                        assert_eq!(
                            call(&p, "window_at", &values, &[lo as u64, hi as u64, i as u64]),
                            Outcome::Returned(Value::I64(child[i])),
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn nested_window_composition_starts_relative_to_immediate_parent() {
    let p = lower(SOURCE);
    let values: Vec<_> = (0..12).map(|i| i * 19 - 120).collect();
    for lo in 0..values.len() {
        for hi in lo + 1..=values.len() {
            let outer = &values[lo..hi];
            for a in 0..outer.len() {
                let b = outer.len();
                let child = &outer[a..b];
                for i in [0, child.len() - 1] {
                    assert_eq!(
                        call(
                            &p,
                            "composed",
                            &values,
                            &[lo as u64, hi as u64, a as u64, b as u64, i as u64]
                        ),
                        Outcome::Returned(Value::I64(values[lo + a + i])),
                    );
                }
            }
        }
    }
    assert_eq!(
        execute(&p, "main", &[], 5000),
        Outcome::Returned(Value::I64(99))
    );
}

#[test]
fn overlapping_shared_children_do_not_change_parent_or_sibling() {
    let p = lower(SOURCE);
    let values = [-42, 9, 13, 51, 100];
    let actual = call(&p, "overlap", &values, &[1, 4, 2, 5]);
    assert_eq!(
        actual,
        Outcome::Returned(Value::Array(vec![
            Value::I64(9),
            Value::I64(13),
            Value::I64(-42)
        ]))
    );
}

fn uint(n: u64) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(n as i128),
    }
}
fn window_function(p: &mut Program) -> &mut rable_mir::Function {
    p.functions
        .iter_mut()
        .find(|f| f.name == "window_len")
        .unwrap()
}
fn child_arg(f: &mut rable_mir::Function) -> &mut Expr {
    f.blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| match s {
            Statement::Call { args, .. } => args
                .iter_mut()
                .find(|a| matches!(a.kind, ExprKind::BorrowSharedSubslice { .. })),
            _ => None,
        })
        .unwrap()
}
fn set_window(f: &mut rable_mir::Function, start: Expr, len: Expr) {
    let ExprKind::BorrowSharedSubslice {
        start: s, len: n, ..
    } = &mut child_arg(f).kind
    else {
        panic!("expected child")
    };
    **s = start;
    **n = len;
}
fn trapped(outcome: Outcome, text: &str) {
    match outcome {
        Outcome::Trapped(message) => assert!(
            message.contains(text),
            "{message:?} did not contain {text:?}"
        ),
        other => panic!("expected trap, got {other:?}"),
    }
}

#[test]
fn raw_mir_checks_actual_capture_not_the_previously_checked_source_extent() {
    let mut p = lower(SOURCE);
    let values = [12, 19, 31];
    // The original source range check (0..1) passes. Replace only the
    // actual child arguments to expose a different extent.
    for (start, len) in [(4, 0), (3, 1), (u64::MAX, 1), (1, u64::MAX)] {
        set_window(window_function(&mut p), uint(start), uint(len));
        trapped(
            call(&p, "window_len", &values, &[0, 1]),
            "shared subslice extent out of bounds",
        );
    }
    set_window(window_function(&mut p), uint(3), uint(0));
    assert_eq!(
        call(&p, "window_len", &values, &[0, 1]),
        Outcome::Returned(Value::U64(0))
    );
    set_window(window_function(&mut p), uint(1), uint(2));
    assert_eq!(
        call(&p, "window_len", &values, &[0, 1]),
        Outcome::Returned(Value::U64(2))
    );
    set_window(
        window_function(&mut p),
        Expr {
            ty: Ty::U64,
            kind: ExprKind::Int(-1),
        },
        uint(0),
    );
    trapped(
        call(&p, "window_len", &values, &[0, 1]),
        "immutable u64 capture",
    );
}

fn block(statements: Vec<Statement>, terminator: Terminator) -> BasicBlock {
    BasicBlock {
        statements,
        terminator,
        invariants: vec![],
        decreases: None,
    }
}

#[test]
fn immutable_capture_must_be_initialized_at_every_reachable_join_and_in_dead_calls() {
    let mut p = lower(SOURCE);
    let f = window_function(&mut p);
    let capture = f.locals.len();
    f.locals.push(Local {
        name: "capture".into(),
        ty: Ty::U64,
        mutable: false,
    });
    set_window(
        f,
        Expr {
            ty: Ty::U64,
            kind: ExprKind::Local(capture),
        },
        uint(0),
    );
    let call=f.blocks.iter().flat_map(|b| &b.statements).find(|s| matches!(s,Statement::Call{args,..} if args.iter().any(|a|matches!(a.kind,ExprKind::BorrowSharedSubslice{..})))).unwrap().clone();
    let Statement::Call { dest, .. } = call else {
        unreachable!()
    };
    let assign = Statement::Assign {
        place: Place::Local(capture),
        value: uint(1),
    };
    let returned = Terminator::Return(Expr {
        ty: Ty::U64,
        kind: ExprKind::Local(dest),
    });
    f.requires.clear();
    f.ensures.clear();
    f.entry = 0;
    f.blocks = vec![
        block(
            vec![],
            Terminator::Branch {
                condition: Expr {
                    ty: Ty::Bool,
                    kind: ExprKind::Bool(true),
                },
                then_block: 1,
                else_block: 2,
            },
        ),
        block(vec![assign.clone()], Terminator::Goto(3)),
        block(vec![], Terminator::Goto(3)),
        block(vec![call.clone()], returned.clone()),
    ];
    // The concrete condition is true, yet all structurally reachable
    // incoming paths must provide initialized captures.
    trapped(call_program(&p), "not definitely initialized");
    window_function(&mut p).blocks[2].statements.push(assign);
    assert_eq!(call_program(&p), Outcome::Returned(Value::U64(0)));
    window_function(&mut p)
        .blocks
        .push(block(vec![call], returned));
    trapped(call_program(&p), "not definitely initialized");
}

fn call_program(p: &Program) -> Outcome {
    call(p, "window_len", &[12, 19, 31], &[0, 1])
}

#[test]
fn malformed_parent_capture_and_non_call_placement_rejected_even_when_dead() {
    let p = lower(SOURCE);
    let mut bad = p.clone();
    let f = window_function(&mut bad);
    let ExprKind::BorrowSharedSubslice { parent, .. } = &mut child_arg(f).kind else {
        unreachable!()
    };
    *parent = usize::MAX;
    trapped(call_program(&bad), "immutable shared slice parameter");

    let mut bad = p.clone();
    let f = window_function(&mut bad);
    let arg = child_arg(f).clone();
    f.blocks.push(block(vec![], Terminator::Return(arg)));
    trapped(call_program(&bad), "outside executable direct call");

    let mut bad = p;
    let f = window_function(&mut bad);
    let id = f.locals.len();
    f.locals.push(Local {
        name: "mutable endpoint".into(),
        ty: Ty::U64,
        mutable: true,
    });
    set_window(
        f,
        Expr {
            ty: Ty::U64,
            kind: ExprKind::Local(id),
        },
        uint(0),
    );
    trapped(call_program(&bad), "immutable u64 capture");
}

#[test]
fn invalid_dynamic_extent_or_relative_index_never_returns() {
    let p = lower(SOURCE);
    let values = [9, 2, 3, 7];
    for args in [[0, 5], [5, 5], [3, 2], [u64::MAX, u64::MAX], [0, u64::MAX]] {
        assert!(matches!(
            call(&p, "window_len", &values, &args),
            Outcome::Trapped(_)
        ));
    }
    for args in [[1, 2, 1], [4, 4, 0], [1, 3, u64::MAX]] {
        assert!(matches!(
            call(&p, "window_at", &values, &args),
            Outcome::Trapped(_)
        ));
    }
    assert!(matches!(
        call(&p, "composed", &values, &[1, 3, 0, 3, 0]),
        Outcome::Trapped(_)
    ));
    assert!(matches!(
        execute(
            &p,
            "window_len",
            &[
                Value::SharedSlice(vec![Value::I64(0); 65]),
                Value::U64(0),
                Value::U64(0)
            ],
            5000
        ),
        Outcome::Trapped(_)
    ));
    assert!(matches!(
        execute(
            &p,
            "window_len",
            &[
                Value::SharedSlice(vec![Value::U64(0)]),
                Value::U64(0),
                Value::U64(1)
            ],
            5000
        ),
        Outcome::Trapped(_)
    ));
}

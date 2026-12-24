//! Independent concrete tests of call-only mutable child windows.
use rable_mir::{Expr, ExprKind, Local, Program, Statement, Ty};
use rable_semantics::{Outcome, Value, execute};

const SOURCE: &str = r#"
#[verified] #[total]
fn rewrite(r: &mut [i64], first: i64, last: i64) -> u64 {
    let n: u64 = (*r).len();
    if n > 0 {
        (*r)[0] = first;
        (*r)[n-1] = last;
    }
    return n;
}

#[verified] #[total]
fn window(r: &mut [i64], lo: u64, hi: u64) -> u64
    requires { lo <= hi && hi <= (*r).len() }
{
    return rewrite(&mut (*r)[lo..hi], -77, 88);
}

#[verified] #[total]
fn observe(r: &mut [i64], lo: u64, hi: u64, i: u64) -> [i64;2]
    requires { lo <= hi && hi <= (*r).len() && i < (*r).len() }
{
    let before: i64 = (*r)[i];
    let child_len: u64 = window(r, lo, hi);
    return [before, (*r)[i]];
}

#[verified] #[total]
fn parent_len(r: &mut [i64], lo: u64, hi: u64) -> u64
    requires { lo <= hi && hi <= (*r).len() }
{
    let child_len: u64 = window(r, lo, hi);
    return (*r).len();
}

#[verified] #[total]
fn nested(r: &mut [i64], lo: u64, hi: u64, a: u64, b: u64, i: u64) -> [i64;2]
    requires { lo <= hi && hi <= (*r).len() && a <= b && b <= hi-lo && i < (*r).len() }
{
    let before: i64 = (*r)[i];
    let n: u64 = window(&mut (*r)[lo..hi], a, b);
    return [before, (*r)[i]];
}

#[verified] #[total]
fn backing() -> [i64;8] {
    let mut a: [i64;8] = [900, 901, 5, 11, 99, -7, 902, 903];
    let n: u64 = window(&mut a[2..6], 1, 3);
    return a;
}

#[verified] #[total]
fn pair(a: &mut [i64], b: &mut [i64]) {
    let x: u64 = rewrite(a, 100, 101);
    let y: u64 = rewrite(b, 200, 201);
    return;
}

#[verified] #[total]
fn peers(a: &mut [i64], b: &mut [i64]) -> [i64;4]
    requires { (*a).len() >= 3 && (*b).len() >= 3 }
{
    pair(&mut (*a)[1..3], &mut (*b)[0..2]);
    return [(*a)[0], (*a)[1], (*b)[0], (*b)[2]];
}

#[verified] #[total]
fn scalar_second(r: &mut [i64], value: i64) -> i64
    requires { (*r).len() == 1 }
{
    (*r)[0] = value;
    return value;
}

#[verified] #[total]
fn scalar_first(value: i64, r: &mut [i64]) -> i64
    requires { (*r).len() == 1 }
{
    (*r)[0] = value;
    return value;
}

#[verified] #[total]
fn later(r: &mut [i64]) -> i64
    requires { (*r).len() >= 1 }
{
    return scalar_second(&mut (*r)[0..1], 77);
}

#[verified] #[total]
fn earlier(r: &mut [i64]) -> i64
    requires { (*r).len() >= 2 }
{
    let n: i64 = scalar_first((*r)[0], &mut (*r)[1..2]);
    return (*r)[1];
}

#[verified] #[total]
fn change_endpoint(r: &mut [i64]) -> u64
    requires { (*r).len() >= 2 }
{
    (*r)[1] = 90;
    return 1;
}

#[verified] #[total]
fn read_then_write(r: &mut [i64]) -> i64
    requires { (*r).len() == 2 }
{
    let before: i64 = (*r)[0];
    (*r)[1] = 123;
    return before;
}

#[verified] #[total]
fn capture(r: &mut [i64]) -> [i64;3]
    requires { (*r).len() >= 3 }
{
    let old_child: i64 = read_then_write(&mut (*r)[change_endpoint(r)..3]);
    return [old_child, (*r)[1], (*r)[2]];
}

#[verified]
fn main() -> i64 { return 7; }
"#;

fn lower() -> Program {
    let ast = rable_syntax::parse(SOURCE).expect("fixture syntax");
    rable_mir::lower(&ast).expect("fixture MIR")
}

fn slice(values: &[i64]) -> Value {
    Value::ExclusiveSlice(values.iter().copied().map(Value::I64).collect())
}

fn array(values: &[i64]) -> Value {
    Value::Array(values.iter().copied().map(Value::I64).collect())
}

fn call(p: &Program, name: &str, values: &[i64], args: &[u64]) -> Outcome {
    let mut input = vec![slice(values)];
    input.extend(args.iter().copied().map(Value::U64));
    execute(p, name, &input, 10000)
}

fn expected(values: &[i64], lo: usize, hi: usize, i: usize) -> i64 {
    if lo < hi && i == hi - 1 {
        88
    } else if lo < hi && i == lo {
        -77
    } else {
        values[i]
    }
}

#[test]
fn relative_windows_restore_parent_geometry_and_exact_frame() {
    let p = lower();
    for n in [0usize, 1, 2, 5, 12, 64] {
        let values: Vec<_> = (0..n).map(|i| i as i64 * 19 - 37).collect();
        for lo in 0..=n {
            for hi in lo..=n {
                assert_eq!(
                    call(&p, "parent_len", &values, &[lo as u64, hi as u64]),
                    Outcome::Returned(Value::U64(n as u64))
                );
                let indices: Vec<_> = if n < 64 {
                    (0..n).collect()
                } else {
                    [
                        0,
                        lo.saturating_sub(1),
                        lo.min(n - 1),
                        hi.saturating_sub(1),
                        hi.min(n - 1),
                        n - 1,
                    ]
                    .into()
                };
                for i in indices {
                    assert_eq!(
                        call(&p, "observe", &values, &[lo as u64, hi as u64, i as u64]),
                        Outcome::Returned(array(&[values[i], expected(&values, lo, hi, i)]))
                    );
                }
            }
        }
    }
}

#[test]
fn nested_windows_splice_only_absolute_selected_interval() {
    let p = lower();
    let values = [i64::MIN, 5, 99, -14, 8, 1, i64::MAX];
    for lo in 0..=values.len() {
        for hi in lo..=values.len() {
            for a in 0..=hi - lo {
                for b in a..=hi - lo {
                    for i in 0..values.len() {
                        assert_eq!(
                            call(
                                &p,
                                "nested",
                                &values,
                                &[lo as u64, hi as u64, a as u64, b as u64, i as u64]
                            ),
                            Outcome::Returned(array(&[
                                values[i],
                                expected(&values, lo + a, lo + b, i)
                            ]))
                        );
                    }
                }
            }
        }
    }
    assert_eq!(
        execute(&p, "backing", &[], 10000),
        Outcome::Returned(array(&[900, 901, 5, -77, 88, -7, 902, 903]))
    );
}

#[test]
fn independent_exclusive_origins_and_endpoint_capture_order() {
    let p = lower();
    assert_eq!(
        execute(
            &p,
            "peers",
            &[slice(&[5, 6, 7]), slice(&[10, 11, 12])],
            10000
        ),
        Outcome::Returned(array(&[5, 100, 200, 12]))
    );
    assert_eq!(
        call(&p, "earlier", &[19, 20], &[]),
        Outcome::Returned(Value::I64(19))
    );
    // Endpoint evaluation changes element 1 before child acquisition;
    // child observes 90, updates element 2 and leaves old parent extent.
    assert_eq!(
        call(&p, "capture", &[10, 11, 12], &[]),
        Outcome::Returned(array(&[90, 90, 123]))
    );
}

fn uint(n: u64) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(n as i128),
    }
}

fn function<'a>(p: &'a mut Program, name: &str) -> &'a mut rable_mir::Function {
    p.functions.iter_mut().find(|f| f.name == name).unwrap()
}

fn child_actuals(f: &mut rable_mir::Function) -> &mut Vec<Expr> {
    f.blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| match s {
            Statement::Call { args, .. }
                if args
                    .iter()
                    .any(|e| matches!(e.kind, ExprKind::BorrowExclusiveSubslice { .. })) =>
            {
                Some(args)
            }
            _ => None,
        })
        .unwrap()
}

fn trap(out: Outcome, text: &str) {
    match out {
        Outcome::Trapped(m) => assert!(m.contains(text), "{m:?} did not contain {text:?}"),
        v => panic!("expected trap, got {v:?}"),
    }
}

#[test]
fn raw_actual_extent_is_checked_independently_of_lowered_checks() {
    let mut p = lower();
    for (lo, len) in [(4, 0), (3, 1), (u64::MAX, 1), (0, u64::MAX)] {
        let args = child_actuals(function(&mut p, "window"));
        let ExprKind::BorrowExclusiveSubslice {
            start, len: count, ..
        } = &mut args[0].kind
        else {
            panic!("child");
        };
        **start = uint(lo);
        **count = uint(len);
        trap(
            call(&p, "window", &[12, 19, 31], &[0, 1]),
            "exclusive subslice extent out of bounds",
        );
    }
}

#[test]
fn raw_sibling_and_later_parent_scalar_read_reject_even_when_dead() {
    let mut p = lower();
    let args = child_actuals(function(&mut p, "peers"));
    let ExprKind::BorrowExclusiveSubslice { parent: first, .. } = args[0].kind else {
        panic!("child");
    };
    let ExprKind::BorrowExclusiveSubslice { parent: second, .. } = &mut args[1].kind else {
        panic!("child");
    };
    *second = first;
    trap(
        execute(&p, "main", &[], 10000),
        "exclusive subslice parent suspended",
    );

    let mut p = lower();
    let args = child_actuals(function(&mut p, "later"));
    let ExprKind::BorrowExclusiveSubslice { parent, .. } = args[0].kind else {
        panic!("child");
    };
    args[1] = Expr {
        ty: Ty::I64,
        kind: ExprKind::Index(
            Box::new(Expr {
                ty: Ty::Slice(Box::new(Ty::I64)),
                kind: ExprKind::Deref(Box::new(Expr {
                    ty: args[0].ty.clone(),
                    kind: ExprKind::Local(parent),
                })),
            }),
            Box::new(uint(0)),
        ),
    };
    trap(
        execute(&p, "main", &[], 10000),
        "exclusive subslice parent suspended",
    );
}

#[test]
fn uninitialized_immutable_capture_and_bad_parent_reject_structurally() {
    let mut p = lower();
    let f = function(&mut p, "window");
    let new = f.locals.len();
    f.locals.push(Local {
        name: "uninitialized_capture".into(),
        mutable: false,
        ty: Ty::U64,
    });
    let args = child_actuals(f);
    let ExprKind::BorrowExclusiveSubslice { start, .. } = &mut args[0].kind else {
        panic!("child");
    };
    **start = Expr {
        ty: Ty::U64,
        kind: ExprKind::Local(new),
    };
    trap(
        execute(&p, "main", &[], 10000),
        "capture is not definitely initialized",
    );

    let mut p = lower();
    let args = child_actuals(function(&mut p, "window"));
    let ExprKind::BorrowExclusiveSubslice { parent, .. } = &mut args[0].kind else {
        panic!("child");
    };
    *parent = usize::MAX;
    trap(
        execute(&p, "main", &[], 10000),
        "exclusive subslice parent must be an immutable exclusive slice parameter",
    );
}

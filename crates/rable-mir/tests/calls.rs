use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn reject(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "missing {needle:?}, got {errors:?}"
    );
}

#[test]
fn forward_calls_scalar_types_and_temp_destinations() {
    let p=lower_src("fn main()->bool{return eq(number(),3);} #[total] fn eq(x:u64,y:u64)->bool{return x==y;} #[total] fn number()->u64{return 3;}").unwrap();
    let main = &p.functions[0];
    let bb = &main.blocks[main.entry];
    let [
        Statement::Call {
            dest: n,
            function: fun,
            args: none,
        },
        Statement::Assign {
            place: Place::Local(arg1),
            value,
        },
        Statement::Assign {
            place: Place::Local(arg2),
            value: lit,
        },
        Statement::Call {
            dest,
            function,
            args,
        },
    ] = bb.statements.as_slice()
    else {
        panic!("unexpected call lowering {:?}", bb.statements)
    };
    assert_eq!(fun, "number");
    assert!(none.is_empty());
    assert_eq!(value.kind, ExprKind::Local(*n));
    assert_eq!(main.locals[*n].ty, Ty::U64);
    assert_eq!(lit.kind, ExprKind::Int(3));
    assert_eq!(lit.ty, Ty::U64);
    assert_eq!(function, "eq");
    assert_eq!(args[0].kind, ExprKind::Local(*arg1));
    assert_eq!(args[1].kind, ExprKind::Local(*arg2));
    assert_eq!(main.locals[*dest].ty, Ty::Bool);
    let Terminator::Return(expr) = &bb.terminator else {
        panic!()
    };
    assert_eq!(expr.kind, ExprKind::Local(*dest));
}
#[test]
fn arithmetic_infers_call_return_without_implicit_cast() {
    lower_src("fn main()->bool{return 2+n()==4;} #[total] fn n()->u64{return 2;}").unwrap();
    reject(
        "fn main()->i64{return n();} #[total] fn n()->u64{return 2;}",
        "expected I64",
    );
}
#[test]
fn call_arguments_are_lowered_left_to_right() {
    let p=lower_src("#[total] fn id(n:i64)->i64{return n;} #[total] fn add(a:i64,b:i64)->i64{return a+b;} fn main()->i64{return add(id(1+2),id(3/1));}").unwrap();
    let b = &p.functions[2].blocks[0];
    let order = b
        .statements
        .iter()
        .filter_map(|s| match s {
            Statement::Check {
                kind: CheckKind::Overflow,
                ..
            } => Some("overflow"),
            Statement::Check {
                kind: CheckKind::Division,
                ..
            } => Some("division"),
            Statement::Call { function, .. } => Some(function.as_str()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(order, ["overflow", "id", "division", "id", "add"]);
}
#[test]
fn short_circuit_calls_live_only_on_evaluated_branch() {
    let p =
        lower_src("fn main()->bool{return false&&flag();} #[total] fn flag()->bool{return true;}")
            .unwrap();
    let f = &p.functions[0];
    let Terminator::Branch {
        then_block,
        else_block,
        ..
    } = f.blocks[f.entry].terminator
    else {
        panic!()
    };
    let calls = |b: usize| {
        f.blocks[b]
            .statements
            .iter()
            .any(|s| matches!(s, Statement::Call { .. }))
    };
    assert!(!calls(f.entry));
    assert!(calls(then_block));
    assert!(!calls(else_block));
}
#[test]
fn recursive_calls_are_rejected_even_on_false_branches() {
    reject("#[total] fn a()->bool{return a();}", "recursive");
    reject(
        "#[total] fn a()->bool{return false&&b();} #[total] fn b()->bool{return a();}",
        "recursive call cycle",
    );
    reject(
        "#[total] fn a()->bool{return b();} #[total] fn b()->bool{return c();} #[total] fn c()->bool{return a();}",
        "recursive call cycle",
    );
}
#[test]
fn helper_eligibility_checked_at_call_sites() {
    reject(
        "fn a()->i64{return b();} fn b()->i64{return 0;}",
        "explicitly #[total]",
    );
    reject(
        "fn a()->i64{return b(0);} #[total] fn b(mut x:i64)->i64{return x;}",
        "immutable",
    );
    reject(
        "fn a()->i64{return b([1,2]);} #[total] fn b(x:[i64;2])->i64{return x[0];}",
        "scalar",
    );
    reject("fn a(){b();} #[total] fn b(){}", "result must be scalar");
    reject(
        "fn a()->i64{return b();} #[total] fn b(x:i64)->i64{return x;}",
        "expects 1 arguments",
    );
    reject(
        "fn a()->i64{return b(true);} #[total] fn b(x:i64)->i64{return x;}",
        "expected I64",
    );
    reject(
        "fn a()->i64{return main();} #[total] fn main()->i64{return 0;}",
        "entrypoint",
    );
    reject("fn a()->i64{return absent();}", "unknown function");
    reject(
        "fn a()->i64{return 0;} fn a()->i64{return 1;}",
        "duplicate function",
    );
}
#[test]
fn contracts_are_pure_and_cannot_call_helpers() {
    reject(
        "fn a()->i64 requires { b() } {return 1;} #[total] fn b()->bool{return true;}",
        "pure specifications",
    );
    reject(
        "fn a()->i64 ensures {result==b()} {return 1;} #[total] fn b()->i64{return 1;}",
        "pure specifications",
    );
    reject(
        "fn a(){while true invariant { b() } {return;}} #[total] fn b()->bool{return true;}",
        "pure specifications",
    );
}
#[test]
fn owned_scalars_and_loans_may_be_copied_but_refs_cannot_escape() {
    lower_src(
        "fn a(mut x:i64)->i64{let r=&mut x;return id(*r);} #[total] fn id(n:i64)->i64{return n;}",
    )
    .unwrap();
    reject(
        "fn a(mut x:i64)->i64{let r=&mut x;return id(r);} #[total] fn id(n:i64)->i64{return n;}",
        "not first-class",
    );
    reject(
        "fn a(mut x:i64)->i64{let r=&mut x;return id(x);} #[total] fn id(n:i64)->i64{return n;}",
        "live exclusive loan",
    );
}

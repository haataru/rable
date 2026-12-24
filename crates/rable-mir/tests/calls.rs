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
        "fn a()->i64{return b([[1,2]]);} #[total] fn b(x:[[i64;2];1])->i64{return x[0][0];}",
        "scalar",
    );
    reject(
        "fn a(){let x=b(); c(x);} #[total] fn b(){} #[total] fn c(x:()){return;}",
        "scalar",
    );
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

#[test]
fn arrays_are_copied_into_distinct_typed_call_arguments() {
    let p=lower_src("fn main()->i64{let mut a:[i64;2]=[1,2];let result_value=pair(a,a);a[0]=0;return result_value;} #[total] fn pair(a:[i64;2],b:[i64;2])->i64{let mut local=a;local[0]=7;return b[0];}").unwrap();
    let f = &p.functions[0];
    let body = &f.blocks[0].statements;
    let pos = body
        .iter()
        .position(|s| matches!(s, Statement::Call { .. }))
        .unwrap();
    let Statement::Call { args, .. } = &body[pos] else {
        panic!()
    };
    let (ExprKind::Local(first), ExprKind::Local(second)) = (&args[0].kind, &args[1].kind) else {
        panic!()
    };
    assert_ne!(first, second);
    for id in [*first, *second] {
        assert_ne!(id, 0);
        assert_eq!(f.locals[id].ty, Ty::Array(Box::new(Ty::I64), 2));
        assert!(!f.locals[id].mutable);
        assert!(body[..pos].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(dest),value:Expr{kind:ExprKind::Local(0),..}} if *dest==id)));
    }
    let callee = &p.functions[1];
    let write = callee.blocks[0]
        .statements
        .iter()
        .find_map(|s| {
            if let Statement::Assign {
                place: Place::Index { local, .. },
                ..
            } = s
            {
                Some(*local)
            } else {
                None
            }
        })
        .unwrap();
    assert!(!callee.params.contains(&write));
}
#[test]
fn array_types_are_exact_and_elements_infer_from_signature() {
    lower_src("fn a()->bool{return b([0,18446744073709551615],[true,false]);} #[total] fn b(x:[u64;2],flags:[bool;2])->bool{return x[0]==0&&flags[0];}").unwrap();
    reject(
        "fn a()->i64{return b([1]);} #[total] fn b(x:[i64;2])->i64{return x[0];}",
        "does not match",
    );
    reject(
        "fn a()->i64{let x:[u64;2]=[1,2];return b(x);} #[total] fn b(x:[i64;2])->i64{return x[0];}",
        "expected Array(I64, 2)",
    );
    reject(
        "fn a()->i64{return b([true,2]);} #[total] fn b(x:[i64;2])->i64{return x[0];}",
        "expected I64",
    );
    reject(
        "fn a()->i64{return b([1])[0][0];} #[total] fn b(x:[i64;1])->[[i64;1];1]{return [x];}",
        "aggregate result must be",
    );
}
#[test]
fn immutable_array_parameters_cannot_be_modified_or_exclusively_borrowed() {
    reject(
        "fn a()->i64{return b([1]);} #[total] fn b(x:[i64;1])->i64{x[0]=0;return x[0];}",
        "immutable binding",
    );
    reject(
        "fn a()->i64{return b([1]);} #[total] fn b(mut x:[i64;1])->i64{ return x[0];}",
        "must be immutable",
    );
    reject(
        "fn a()->i64{return b([1]);} #[total] fn b(x:[i64;1])->i64{let r=&mut x;return (*r)[0];}",
        "exclusively borrow immutable",
    );
    lower_src("fn a()->i64{return b([1]);} #[total] fn b(x:[i64;1])->i64{let mut copy=x;let r=&mut copy;(*r)[0]=2;return x[0]+(*r)[0];}").unwrap();
}
#[test]
fn flattened_abi_word_bound_and_empty_arrays() {
    lower_src("fn a(x:[i64;16],y:[bool;16])->i64{return b(x,[],y);} #[total] fn b(x:[i64;16],z:[u64;0],y:[bool;16])->i64{return x[0];}").unwrap();
    reject(
        "fn a(x:[i64;16],y:[bool;16])->i64{return b(x,y,0);} #[total] fn b(x:[i64;16],y:[bool;16],z:i64)->i64{return x[0];}",
        "exceeds 32 flattened ABI words",
    );
    reject(
        "fn a(x:[i64;17])->i64{return b(x);} #[total] fn b(x:[i64;17])->i64{return x[0];}",
        "length <= 16",
    );
    lower_src("fn a()->bool{return b([]);} #[total] fn b(x:[bool;0])->bool{return x.len()==0;}")
        .unwrap();
    let names = (0..33)
        .map(|i| format!("x{i}:i64"))
        .collect::<Vec<_>>()
        .join(",");
    let args = (0..33).map(|_| "0").collect::<Vec<_>>().join(",");
    reject(
        &format!("fn a()->i64{{return b({args});}} #[total] fn b({names})->i64{{return 0;}}"),
        "exceeds 32 flattened ABI words",
    );
}
#[test]
fn array_arguments_preserve_contracts_and_lexical_loan_rules() {
    let p=lower_src("fn main()->i64{let mut a:[i64;2]=[1,2];let loan=&mut a;return sorted_first(*loan);} #[total] fn sorted_first(a:[i64;2])->i64 requires {a[0]<=a[1]} ensures {result==old(a)[0]} {return a[0];}").unwrap();
    assert_eq!(p.functions[1].requires.len(), 1);
    let ExprKind::Binary(BinOp::Eq, _, rhs) = &p.functions[1].ensures[0].kind else {
        panic!()
    };
    let ExprKind::Index(arr, _) = &rhs.kind else {
        panic!()
    };
    assert_eq!(arr.kind, ExprKind::Old(0));
    reject(
        "fn a(mut x:[i64;1])->i64{let r=&mut x;return b(x);} #[total] fn b(x:[i64;1])->i64{return x[0];}",
        "live exclusive loan",
    );
    reject(
        "fn a(mut x:[i64;1])->i64{let r=&mut x;return b(r);} #[total] fn b(x:[i64;1])->i64{return x[0];}",
        "not first-class",
    );
}

#[test]
fn unit_helpers_have_typed_call_destinations_and_explicit_or_implicit_returns() {
    let p = lower_src("#[total] fn set(r:&mut [i64;2])->() ensures {(*r)[0]==7} {(*r)[0]=7;} #[total] fn relay(r:&mut [i64;2])->(){set(r);return;} fn main()->i64{let mut a:[i64;2]=[0,0];relay(&mut a);return a[0];}").unwrap();
    for f in &p.functions[..2] {
        assert_eq!(f.ret, Ty::Unit);
        assert!(f.blocks.iter().any(|b| matches!(&b.terminator, Terminator::Return(e) if e.ty == Ty::Unit && e.kind == ExprKind::Unit)));
    }
    for f in &p.functions[1..] {
        assert!(
            f.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s, Statement::Call {dest, ..} if f.locals[*dest].ty == Ty::Unit))
        );
    }
    lower_src("fn main(){let u=helper();return u;} #[total] fn helper(){}").unwrap();
    reject(
        "fn main()->i64{return helper();} #[total] fn helper(){}",
        "expected I64",
    );
    reject("fn main(){helper();} fn helper(){}", "explicitly #[total]");
}

use rable_mir::*;
fn program(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn f(src: &str) -> Function {
    program(src).unwrap().functions.remove(0)
}
fn fail(src: &str, needle: &str) {
    let diagnostic = &program(src).unwrap_err()[0];
    assert!(
        diagnostic.message.contains(needle),
        "expected {needle:?}, got {diagnostic:?}"
    );
    assert!(
        src.is_char_boundary(diagnostic.span.start) && src.is_char_boundary(diagnostic.span.end)
    );
}

#[test]
fn contracts_resolve_entry_and_result_without_runtime_check() {
    let x =
        f("fn inc(mut a:i64)->i64 requires {a<10} ensures {result==old(a)+1} {a=a+1;return a;}");
    assert_eq!(x.params, vec![0]);
    assert!(matches!(x.ensures[0].kind, ExprKind::Binary(BinOp::Eq, ..)));
    let checks: Vec<_> = x
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Check { kind, .. } = s {
                Some(*kind)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(checks, [CheckKind::Overflow]);
    fail(
        "fn f()->i64 { return result; }",
        "only valid in a postcondition",
    );
    fail(
        "fn f(x:i64)->i64 requires {old(x)>0} {return x;}",
        "only valid in a postcondition",
    );
}
#[test]
fn lexical_bindings_and_control_flow() {
    let x = f("fn f(x:i64)->i64 {if x==0 {let x=true;if x {return 1;} }return x;}");
    assert_eq!(x.locals.iter().filter(|l| l.name == "x").count(), 2);
    assert!(
        x.blocks
            .iter()
            .all(|b| !matches!(b.terminator, Terminator::Unreachable))
    );
    fail(
        "fn f()->i64 {if true {let z=1;} return z;}",
        "unknown local",
    );
    fail("fn f()->i64 {let x=x;return x;}", "unknown local");
    fail("fn f()->i64 {if true {return 1;}}", "reachable fallthrough");
    fail(
        "fn f(x:bool)->i64 {if x {return 1;}else{return 2;} return 3;}",
        "unreachable",
    );
    fail("fn f(){let x=1;x=2;}", "immutable");
}
#[test]
fn arithmetic_types_and_machine_limits() {
    f("fn f(a:u64)->u64 {let b:u64=18446744073709551615; return 0+a+b;}");
    f("fn f()->i64{return -9223372036854775808;}");
    fail(
        "fn f()->i64{return 9223372036854775808;}",
        "cannot be represented",
    );
    fail("fn f(a:u64,b:i64)->bool{return a<b;}", "expected U64");
    fail("fn f()->bool{return 1+2;}", "cannot compare or compute");
    fail(
        "fn f()->bool{return true<false;}",
        "cannot compare or compute",
    );
}
#[test]
fn bounds_and_rhs_checks_are_ordered_before_store() {
    let x = f("fn f(mut a:[i64;2],i:i64,n:i64)->i64 {a[i+1]=8/n;return a[1];}");
    let checks: Vec<_> = x.blocks[0]
        .statements
        .iter()
        .filter_map(|s| {
            if let Statement::Check { id, kind, .. } = s {
                Some((*id, *kind))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        checks,
        [
            (0, CheckKind::Division),
            (1, CheckKind::Overflow),
            (2, CheckKind::Bounds),
            (3, CheckKind::Bounds)
        ]
    );
    let pos = x.blocks[0]
        .statements
        .iter()
        .position(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::Index { .. },
                    ..
                }
            )
        })
        .unwrap();
    assert!(matches!(
        x.blocks[0].statements[pos - 1],
        Statement::Check {
            kind: CheckKind::Bounds,
            ..
        }
    ));
    fail("fn f(a:[i64;2]){a[0]=1;}", "immutable");
    fail("fn f()->i64{return [1,2][false];}", "index must");
}
#[test]
fn short_circuit_does_not_eagerly_execute_checked_rhs() {
    let x = f("fn f(n:i64)->bool {return n!=0 && 2/n>0;}");
    let Terminator::Branch {
        then_block,
        else_block,
        ..
    } = x.blocks[x.entry].terminator
    else {
        panic!()
    };
    let divide = |id: usize| {
        x.blocks[id].statements.iter().any(|s| {
            matches!(
                s,
                Statement::Check {
                    kind: CheckKind::Division,
                    ..
                }
            )
        })
    };
    assert!(divide(then_block));
    assert!(!divide(x.entry));
    assert!(!divide(else_block));
    let Terminator::Goto(a) = x.blocks[then_block].terminator else {
        panic!()
    };
    let Terminator::Goto(b) = x.blocks[else_block].terminator else {
        panic!()
    };
    assert_eq!(a, b);
}
#[test]
fn loop_header_owns_annotations_and_every_backedge_reenters_header() {
    let x = f(
        "#[total] fn f(mut n:u64)->u64 {while n>0 invariant {n>=0} decreases {n} {n=n-1;}return n;}",
    );
    let Terminator::Goto(header) = x.blocks[0].terminator else {
        panic!()
    };
    let h = &x.blocks[header];
    assert_eq!(h.invariants.len(), 1);
    assert_eq!(h.decreases.as_ref().unwrap().ty, Ty::U64);
    let Terminator::Branch { then_block, .. } = h.terminator else {
        panic!()
    };
    assert_eq!(x.blocks[then_block].terminator, Terminator::Goto(header));
    fail("#[total] fn f(){while true {}}", "requires a decreases");
}
#[test]
fn quantified_indices_and_types() {
    let x = f("fn f(a:[i64;2])->bool ensures {forall i:i64 in 0..2 {a[i]==i}} {return true;}");
    let ExprKind::Quantifier { local, body, .. } = &x.ensures[0].kind else {
        panic!()
    };
    assert!(!x.params.contains(local));
    assert_eq!(body.ty, Ty::Bool);
    fail(
        "fn f()->bool {return forall i:i64 in 0..2 {true};}",
        "not executable",
    );
    fail("fn f(){let a:[i64;2]=[1];}", "does not match");
    fail("fn f(){let a=[];}", "empty array");
}
#[test]
fn unsupported_forms_fail_closed() {
    fail("fn apply(x:i64)->i64{return other(x);}", "not supported");
    fail("struct Node {x:[[i64;1];2]}", "record fields");
    fail("enum E{A([[i64;2];2]),B}", "payload-bearing");
    fail("fn g<T>(x:Unknown){}", "unknown nominal type");
    fail("fn f(x:&i64){}", "references");
}

#[test]
fn lexical_loans_erase_to_the_exact_target_without_a_reference_value() {
    let x = f(
        "fn f(mut arr:[i64;2])->i64 {if true {let r:&mut [i64;2]=&mut arr;(*r)[0]=7;} let s=&arr; let t=&arr; return (*s)[0]+(*t)[0];}",
    );
    assert!(x.locals.iter().all(|l| !matches!(l.ty, Ty::Ref { .. })));
    assert!(
        x.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(
                s,
                Statement::Assign {
                    place: Place::Index { local: 0, .. },
                    ..
                }
            ))
    );
    f("fn f(mut n:u64)->u64 {let r=&mut n;*r=1+*r;return *r;}");
    f("fn f(mut n:i64)->i64 {while n>0 {let r=&mut n; *r=*r-1;}return n;}");
    f("fn f(mut n:i64)->i64 {if true {let r=&n;assert(*r==n);}n=4;return n;}");
}
#[test]
fn conflicting_and_escaping_loans_are_rejected() {
    for src in [
        "fn f(mut x:i64){let r=&mut x;x=2;}",
        "fn f(mut x:i64){let r=&mut x;let n=x;}",
        "fn f(mut x:i64){let r=&x; let q=&mut x;}",
        "fn f(mut x:i64){let r=&mut x;let q=&x;}",
        "fn f(mut x:i64){let r=&mut x;let q=&mut x;}",
        "fn f(mut x:i64){let r=&x;if true {let r=1;x=2;}}",
    ] {
        fail(src, "loan");
    }
    fail("fn f(mut x:i64){let r=&x;*r=2;}", "shared loan");
    fail(
        "fn f(mut x:i64){let r=&mut x;let a=[r];}",
        "not first-class",
    );
    fail("fn f(x:i64)->i64{let r=&x;return r;}", "not first-class");
    fail("fn f(x:i64){let r=&mut x;}", "immutable");
    fail("fn f(mut x:i64){let r=&mut x;let s=&*r;}", "reborrow");
    fail("fn f(mut a:[i64;4]){let r=&a[0];}", "whole owned local");
    fail("fn f(mut x:i64){let q:&i64=&mut x;}", "mutability differs");
}

#[test]
fn quantifier_shadowing_does_not_change_old_parameter_meaning() {
    fail(
        "fn f(x:i64)->i64 ensures {forall x:i64 in 0..1 {old(x)==0}} {return x;}",
        "not a local binder",
    );
    let f = f("fn f(x:i64)->i64 ensures {forall i:i64 in 0..x {old(x)>=i}} {return x;}");
    assert_eq!(f.params, [0]);
}

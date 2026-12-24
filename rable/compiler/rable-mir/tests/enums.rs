use rable_mir::*;
fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn nominal_tags_and_exact_equality() {
    let p = lower_src("enum State{Idle,Ready,Done} fn f(a:State)->bool{return State::Ready==a;}")
        .unwrap();
    let f = &p.functions[0];
    let t = Ty::Enum {
        name: "State".into(),
        variants: vec!["Idle".into(), "Ready".into(), "Done".into()],
    };
    assert_eq!(f.locals[0].ty, t);
    let Terminator::Return(expr) = &f.blocks[0].terminator else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, left, right) = &expr.kind else {
        panic!()
    };
    assert_eq!(left.kind, ExprKind::EnumVariant(1));
    assert_eq!(left.ty, t);
    assert_eq!(right.kind, ExprKind::Local(0));
    assert_eq!(right.ty, t);
    lower_src("enum S{A,B} fn f(s:S)->bool{return s!=S::B;}").unwrap();
    fail(
        "enum A{X} enum B{X} fn f(a:A,b:B)->bool{return a==b;}",
        "expected Enum",
    );
    fail(
        "enum A{X} enum B{X} fn f(a:A)->A{return B::X;}",
        "expected Enum",
    );
    fail(
        "enum S{X} fn f(s:S)->bool{return s==0;}",
        "cannot be represented as Enum",
    );
    fail(
        "enum S{X} fn f(s:S)->bool{return s<S::X;}",
        "cannot compare",
    );
    fail("enum S{X} fn f(s:S)->S{return s+s;}", "cannot compare");
    fail(
        "enum S{X} fn f(s:S)->i64{return cast::<i64>(s);}",
        "cast operand must be an integer",
    );
    fail(
        "enum S{X} fn f()->S{return cast::<S>(0);}",
        "cast target must be an integer",
    );
}
#[test]
fn match_scrutinee_once_source_order_and_final_guard() {
    let p=lower_src("enum S{A,B,C} #[total] fn source()->S ensures {result==S::C}{return S::C;} fn main()->i64{match source(){S::C=>{return 8;},S::A=>{return 1;},S::B=>{return 4;}}}").unwrap();
    let f = &p.functions[1];
    let bb = &f.blocks[0];
    let [
        Statement::Call { function, dest, .. },
        Statement::Assign {
            place: Place::Local(snapshot),
            value,
        },
    ] = bb.statements.as_slice()
    else {
        panic!()
    };
    assert_eq!(function, "source");
    assert_eq!(value.kind, ExprKind::Local(*dest));
    let Terminator::Branch {
        condition,
        then_block,
        else_block,
    } = &bb.terminator
    else {
        panic!()
    };
    let check_tag = |e: &Expr, n: usize| {
        let ExprKind::Binary(BinOp::Eq, base, tag) = &e.kind else {
            panic!()
        };
        assert_eq!(base.kind, ExprKind::Local(*snapshot));
        assert_eq!(tag.kind, ExprKind::EnumVariant(n));
    };
    check_tag(condition, 2);
    assert!(matches!(
        f.blocks[*then_block].terminator,
        Terminator::Return(_)
    ));
    let Terminator::Branch {
        condition,
        else_block,
        ..
    } = &f.blocks[*else_block].terminator
    else {
        panic!()
    };
    check_tag(condition, 0);
    let Terminator::Branch {
        condition,
        then_block,
        else_block,
    } = &f.blocks[*else_block].terminator
    else {
        panic!()
    };
    check_tag(condition, 1);
    assert!(matches!(
        f.blocks[*then_block].terminator,
        Terminator::Return(_)
    ));
    assert!(matches!(
        f.blocks[*else_block].terminator,
        Terminator::Unreachable
    ));
    assert!(
        !f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s, Statement::Check { .. }))
    );
    assert_eq!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter(|s| matches!(s, Statement::Call { .. }))
            .count(),
        1
    );
    assert_eq!(
        f.blocks
            .iter()
            .filter(|b| matches!(b.terminator, Terminator::Unreachable))
            .count(),
        1
    );
}
#[test]
fn match_arm_scopes_copy_and_join_behavior() {
    let p=lower_src("enum S{A,B} fn f(mut s:S)->S{let copy=s;match s{S::A=>{let n=1;s=S::B;},S::B=>{let n=2;return copy;}}return s;}").unwrap();
    let f = &p.functions[0];
    assert_eq!(f.locals.iter().filter(|l| l.name == "n").count(), 2);
    assert_eq!(
        f.blocks
            .iter()
            .filter(|b| matches!(b.terminator, Terminator::Unreachable))
            .count(),
        1
    );
    lower_src("enum S{A} fn f(s:S)->i64{match s{S::A=>{return 1;}}}").unwrap();
    fail(
        "enum S{A,B} fn f(s:S)->i64{match s{S::A=>{let x=1;},S::B=>{let x=2;}}return x;}",
        "unknown local",
    );
    fail(
        "enum S{A,B} fn f(s:S)->i64{match s{S::A=>{return 1;},S::B=>{return 2;}}return 3;}",
        "unreachable",
    );
    fail(
        "enum S{A,B} fn f(s:S)->i64{match s{S::A=>{return 1;},S::B=>{}}}",
        "reachable fallthrough",
    );
}
#[test]
fn invalid_arm_partitions_and_types_rejected() {
    fail("enum S{A,B} fn f(s:S){match s{S::A=>{}}}", "nonexhaustive");
    fail(
        "enum S{A,B} fn f(s:S){match s{S::A=>{},S::A=>{},S::B=>{}}}",
        "duplicate match",
    );
    fail(
        "enum S{A,B} fn f(s:S){match s{S::A=>{},S::B=>{},S::C=>{}}}",
        "unknown match variant",
    );
    fail(
        "enum S{A} enum T{A} fn f(s:S){match s{T::A=>{}}}",
        "expected enum 'S'",
    );
    fail(
        "enum S{A} fn f(s:i64){match s{S::A=>{}}}",
        "scrutinee must be an enum",
    );
}
#[test]
fn enum_helpers_contracts_and_abi() {
    let p=lower_src("enum S{A,B} #[total] fn h(x:S)->S requires{x==S::A} ensures{result!=old(x)}{return S::B;} fn main()->bool{return h(S::A)==S::B;}").unwrap();
    assert!(matches!(p.functions[0].ret, Ty::Enum { .. }));
    let ExprKind::Binary(BinOp::Ne, left, right) = &p.functions[0].ensures[0].kind else {
        panic!()
    };
    assert_eq!(left.kind, ExprKind::Result);
    assert_eq!(right.kind, ExprKind::Old(0));
    let f = &p.functions[1];
    assert!(f.blocks[0].statements.iter().any(|s|matches!(s,Statement::Call{dest,args,..} if matches!(f.locals[*dest].ty,Ty::Enum{..})&& matches!(args[0].ty,Ty::Enum{..}))));
    lower_src("enum S{A} #[total] fn f(x:[u8;16],y:[u8;15],s:S)->S{return s;} fn g(x:[u8;16],y:[u8;15],s:S)->S{return f(x,y,s);}").unwrap();
    fail(
        "enum S{A} #[total] fn f(x:[u8;16],y:[u8;16],s:S)->S{return s;} fn g(x:[u8;16],y:[u8;16],s:S)->S{return f(x,y,s);}",
        "exceeds 32 flattened ABI words",
    );
    fail(
        "enum S{A} #[total] fn f(mut s:S)->S{return s;} fn g(s:S)->S{return f(s);}",
        "must be immutable",
    );
    fail(
        "enum S{A} fn f()->S{return S::A;} fn g()->S{return f();}",
        "explicitly #[total]",
    );
    fail(
        "enum S{A} #[total] fn main()->S{return S::A;}",
        "entrypoint cannot return an enum",
    );
}
#[test]
fn invalid_enum_declarations_and_nesting_rejected() {
    fail("enum S{}", "unit variants");
    fail("enum S<T>{A(S<T>)}", "generic enum payload");
    fail("enum S{A([[i64;2];2])}", "payload-bearing");
    fail("enum S{A,A}", "duplicate enum variant");
    fail("enum S{A} enum S{B}", "conflicting enum name");
    fail("enum S{A} struct S{x:i64}", "conflicting enum name");
    fail("enum S{A} fn S(){}", "conflicting enum name");
    fail("enum S{A} fn f()->S{return S::B;}", "unknown variant");
    fail("fn f()->i64{let x=Nope::A;return 0;}", "unknown enum");
    fail("struct S{x:i64} fn f(){let x=S::A;}", "not an enum");
    fail("enum S{A} fn f(){let x=new S{x:1};}", "not a record");
    fail("enum S{A} struct X{s:S}", "record fields");
    fail("enum S{A} fn f(a:[S;1]){}", "arrays of enums");
    fail("enum S{A} fn f(){let a=[S::A];}", "arrays of enums");
    fail("enum S{A} fn f(a:S){let r=&a;}", "enum references");
    fail("enum S{A} fn f(a:&S){}", "references");
    fail(
        "enum S{A} fn f()->bool ensures {forall i:S in S::A..S::A {true}}{return true;}",
        "quantifier binder",
    );
    let variants = (0..17)
        .map(|i| format!("V{i}"))
        .collect::<Vec<_>>()
        .join(",");
    fail(&format!("enum S{{{variants}}}"), "unit variants");
}

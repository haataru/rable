use rable_mir::*;
use rable_syntax as ast;

fn parse(src: &str) -> ast::Program {
    ast::parse(src).expect("fixture parses")
}
fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&parse(src))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn direct_ast_specialization_is_concrete_and_deterministic() {
    let mut p = parse(
        "#[total] fn identity<T>(x:T)->T ensures {result==old(x)} {return x;} fn f(x:i16)->i16{return identity(x);}",
    );
    let ast::StmtKind::Return(Some(e)) = &mut p.functions[1].body[0].kind else {
        panic!()
    };
    let ast::ExprKind::Call(name, args) = &e.kind else {
        panic!()
    };
    e.kind = ast::ExprKind::GenericCall {
        name: name.clone(),
        type_args: vec![ast::Type::I16],
        args: args.clone(),
    };
    let lowered = lower(&p).unwrap();
    assert_eq!(lowered.functions.len(), 2);
    let name = "__rable_mono_fn_8_identity_i16";
    assert!(
        lowered.functions[0].blocks[0]
            .statements
            .iter()
            .any(|s| matches!(s,Statement::Call{function,..} if function==name))
    );
    let instance = lowered.functions.iter().find(|f| f.name == name).unwrap();
    assert_eq!(instance.ret, Ty::I16);
    assert_eq!(instance.locals[instance.params[0]].ty, Ty::I16);
    assert_eq!(lowered, lower(&p).unwrap());
}

#[test]
fn unused_templates_are_structurally_validated_not_universally_typechecked() {
    let p = lower_src(
        "fn id<T>(x:T)->T{return x;} fn math<T>(x:T)->T{return x+1;} fn main()->i64{return 1;}",
    )
    .unwrap();
    assert_eq!(p.functions.len(), 1);
    fail(
        "fn f<T,T>(x:T)->T{return x;}",
        "duplicate generic parameter",
    );
    fail("fn f<A,B,C,D,E>(){}", "1..=4");
    fail("fn f<T>(x:T)->T{ return unknown; }", "unknown local");
    fail("fn f<T>(x:T)->U{ return x; }", "unknown nominal type");
    fail("fn f<T>(x:T,x:T)->T{ return x; }", "duplicate local");
    fail(
        "fn f<T>(x:T)->T{if true{let y=x;}return y;}",
        "unknown local",
    );
    fail("fn f<T>(x:T)->T{return missing(x);}", "unknown function");
    fail(
        "fn f<T>(x:T)->T{return f(x);}",
        "requires explicit type arguments",
    );
    fail("fn main<T>(){}", "generic main");
}

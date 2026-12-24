use rable_mir::BinOp;
use rable_mir::resource_program::*;

const LIB: &str = r#"
#[verified] fn make() -> Vec<u8> effects [Alloc]
ensures { proof_fresh_owner(result) }
ensures { proof_len(result)==0 && proof_cap(result)==0 }
{ let v:Vec<u8>=vec_empty::<u8>(); return v; }
#[verified] fn pass(v:Vec<u8>) -> Vec<u8> effects [Alloc]
ensures { proof_same_owner(result,old(v)) }
ensures { proof_len(result)==proof_len(old(v)) && proof_cap(result)==proof_cap(old(v)) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(result,i)==proof_at(old(v),i) } }
{ return v; }
#[verified] fn reserve(v:&mut Vec<u8>,n:u64)->bool effects [Alloc]
requires { n<=64 }
ensures { proof_len(v)==proof_len(old(v)) }
ensures { result || proof_cap(v)==proof_cap(old(v)) }
{ return vec_try_reserve(v,n); }
#[verified] fn push(v:&mut Vec<u8>,x:u8)->bool effects [Alloc]
ensures { result == (proof_len(old(v)) < proof_cap(old(v))) }
ensures { proof_cap(v)==proof_cap(old(v)) }
ensures { (result && proof_len(v)==proof_len(old(v))+1) || (!result && proof_len(v)==proof_len(old(v))) }
ensures { forall i:u64 in 0..proof_len(old(v)) {proof_at(v,i)==proof_at(old(v),i)} }
ensures { !result || proof_at(v,proof_len(old(v)))==x }
{ return vec_try_push(v,x); }
#[verified] fn inspect(v:&Vec<u8>)->u64 effects [Alloc]
ensures { result==proof_len(v) }
{ return vec_len(v); }
"#;
const MAIN: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==0||result==1}
{
    let mut v:Vec<u8>=make();
    let ok:bool=reserve(&mut v,1);
    if ok {} else {vec_drop(v);return 0;}
    let pushed:bool=push(&mut v,42);
    if pushed {} else {vec_drop(v);return 0;}
    let w:Vec<u8>=pass(v);
    let length:u64=inspect(&w);
    vec_drop(w);
    return length;
}
"#;
fn source() -> String {
    format!("{LIB}{MAIN}")
}
fn lower(s: &str) -> Result<ResourceProgram, Vec<rable_syntax::Diagnostic>> {
    lower_source(&rable_syntax::parse(s)?)
}
fn rejects(s: &str, message: &str) {
    let d = lower(s).expect_err(s);
    assert!(
        d[0].message.contains(message),
        "expected {message}, got {:?}",
        d[0]
    );
}
#[test]
fn ordinary_helpers_actual_calls_ownership_and_contract_shapes() {
    let p = lower(&source()).unwrap();
    let c = check(&p).unwrap();
    assert_eq!(p.functions.len(), 6);
    assert_eq!(p.functions[0].return_origin, Some(ReturnOrigin::Fresh));
    assert_eq!(
        p.functions[1].return_origin,
        Some(ReturnOrigin::TransferParam(0))
    );
    assert_eq!(p.functions[1].ensures.len(), 2);
    assert!(matches!(
        p.functions[1].ensures[1].kind,
        ContractKind::Forall { .. }
    ));
    assert_eq!(p.functions[2].params[0].mode, ParamMode::Mut);
    assert_eq!(p.functions[4].params[0].mode, ParamMode::Share);
    let main = &p.functions[p.entry];
    let calls = main
        .blocks
        .iter()
        .flat_map(|b| &b.ops)
        .filter_map(|op| match op {
            ResourceOp::Call { callee, args, dest } => Some((*callee, args, dest)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 5);
    assert!(matches!(calls[0],(0,args,CallDest::Owner(_)) if args.is_empty()));
    assert!(
        matches!(calls[1],(2,args,CallDest::Scalar(_)) if matches!(args.as_slice(),[CallArg::Mut(_),CallArg::Scalar(Operand::U64(1))]))
    );
    assert!(
        matches!(calls[3],(1,args,CallDest::Owner(_)) if matches!(args.as_slice(),[CallArg::Take(_)]))
    );
    assert_eq!(c.functions[p.entry].peak_owners, 1);
    assert_eq!(c.functions[p.entry].depth, 2);
}
#[test]
fn owner_move_drop_and_borrow_alias_fail_closed() {
    rejects(
        &source().replace("let length:u64=inspect(&w);", "let length:u64=inspect(&v);"),
        "use after move",
    );
    rejects(&source().replace("vec_drop(w);", ""), "OutstandingOwner");
    rejects(
        &source().replace("let mut v:Vec<u8>=make();", "let v:Vec<u8>=make();"),
        "borrow mode",
    );
    rejects(
        &source().replace("reserve(&mut v,1)", "reserve(v,1)"),
        "explicit borrow",
    );
    rejects(
        &source().replace(
            "let w:Vec<u8>=pass(v);",
            "let w:Vec<u8>=pass(v); vec_drop(v);",
        ),
        "use after move",
    );
    rejects(
        &source().replace("return vec_try_push(v,x)", "return vec_try_push(&mut v,x)"),
        "primitive requires",
    );
}
#[test]
fn explicit_scope_cleanup_and_borrowed_forwarding_baseline() {
    let s = format!(
        "{LIB} #[verified] fn main() effects [Alloc] ensures {{true}} {{if true {{let v:Vec<u8>=make();}} return;}}"
    );
    rejects(&s, "scope exit");
    let s = format!(
        "{LIB} #[verified] fn main() effects [Alloc] ensures {{true}} {{let v:Vec<u8>=make(); if true {{vec_drop(v);}} return;}}"
    );
    rejects(&s, "incoming branches");
    let s = format!(
        "{LIB} #[verified] fn forward(v:&mut Vec<u8>)->bool effects [Alloc] ensures {{true}} {{return reserve(v,1);}} #[verified] fn main() effects [Alloc] ensures {{true}} {{return;}}"
    );
    rejects(&s, "borrowed formal forwarding");
    let s = format!(
        "{LIB} #[verified] fn alias(a:&Vec<u8>,b:&mut Vec<u8>) effects [Alloc] ensures {{true}} {{return;}} #[verified] fn main() effects [Alloc] ensures {{true}} {{let mut v:Vec<u8>=make(); alias(&v,&mut v); vec_drop(v); return;}}"
    );
    rejects(&s, "aliased exclusive");
}
#[test]
fn source_requires_exact_provenance_and_ghost_context() {
    rejects(
        &source().replace("ensures { proof_fresh_owner(result) }", ""),
        "provenance",
    );
    rejects(
        &source().replace(
            "proof_same_owner(result,old(v))",
            "proof_fresh_owner(result)",
        ),
        "InvalidOrigin",
    );
    rejects(
        &source().replace(
            "proof_len(old(v)) && proof_cap(result)",
            "proof_len(v) && proof_cap(result)",
        ),
        "current snapshot",
    );
    rejects(
        &source().replace("requires { n<=64 }", "requires { proof_len(old(v))==0 }"),
        "old snapshot",
    );
    rejects(
        &source().replace("forall i:u64", "forall v:u64"),
        "fresh bounded forall",
    );
    rejects(
        &source().replace("proof_at(v,proof_len(old(v)))", "proof_at(v,false)"),
        "scalar literal",
    );
}
#[test]
fn scalar_short_circuit_is_real_cfg_not_eager_rhs() {
    let s = "#[verified] fn main()->bool effects [Alloc] ensures {true} { let x:u64=0; return false && x-1==0; }";
    let p = lower(s).unwrap();
    let f = &p.functions[p.entry];
    assert!(
        f.blocks[0]
            .ops
            .iter()
            .all(|op| !matches!(op, ResourceOp::Binary { op: BinOp::Sub, .. }))
    );
    let ResourceExit::Branch {
        condition,
        then_block,
        ..
    } = f.blocks[0].exit
    else {
        panic!()
    };
    assert_eq!(condition, Operand::Bool(false));
    assert!(
        f.blocks[then_block]
            .ops
            .iter()
            .any(|op| matches!(op, ResourceOp::Binary { op: BinOp::Sub, .. }))
    );
}
#[test]
fn old_profile_lowering_routes_and_unsupported_source_forms() {
    let ast = rable_syntax::parse(&source()).unwrap();
    assert!(rable_mir::byte_buffer::lower_source_multi(&ast).is_err());
    assert!(rable_mir::byte_buffer::lower_source_file(&ast).is_err());
    assert!(rable_mir::lower(&ast).is_err());
    rejects(
        &source().replace("effects [Alloc]", "effects [Alloc,Io]"),
        "exactly effects",
    );
    rejects(
        &source().replace(
            "let length:u64=inspect(&w);",
            "let length:u64=inspect(&w)+1;",
        ),
        "resource calls must be complete",
    );
}

#[test]
fn lexical_shadowing_does_not_consume_outer_owner() {
    let source = format!(
        "{LIB} #[verified] fn main() effects [Alloc] ensures {{true}} {{
        let v:Vec<u8>=make();
        if true {{let v:Vec<u8>=make(); vec_drop(v);}} else {{}}
        vec_drop(v);
        return;
    }}"
    );
    let p = lower(&source).unwrap();
    assert_eq!(check(&p).unwrap().functions[p.entry].peak_owners, 2);
    rejects(
        &source.replace("vec_drop(v);} else", "} else"),
        "scope exit",
    );
}
#[test]
fn alias_take_order_and_result_provenance_near_misses() {
    let source = format!("{LIB} #[verified] fn use_two(a:&Vec<u8>,b:Vec<u8>) effects [Alloc] ensures {{true}} {{vec_drop(b);return;}}
        #[verified] fn main() effects [Alloc] ensures {{true}} {{let v:Vec<u8>=make(); use_two(&v,v); return;}}");
    rejects(&source, "aliasing take");
    let source = format!("{LIB} #[verified] fn use_two(a:Vec<u8>,b:&Vec<u8>) effects [Alloc] ensures {{true}} {{vec_drop(a);return;}}
        #[verified] fn main() effects [Alloc] ensures {{true}} {{let v:Vec<u8>=make(); use_two(v,&v); return;}}");
    rejects(&source, "use after move");
    let source = source.replace(
        "proof_same_owner(result,old(v))",
        "proof_same_owner(result,old(v)) } ensures { proof_fresh_owner(result)",
    );
    rejects(&source, "exactly one owner return provenance");
}
#[test]
fn branch_locals_must_be_accounted_for_on_early_return() {
    let source = format!(
        "{LIB} #[verified] fn main() effects [Alloc] ensures {{true}} {{
        if true {{let v:Vec<u8>=make(); return;}} else {{return;}}
    }}"
    );
    rejects(&source, "OutstandingOwner");
}

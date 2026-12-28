use rable_mir::{
    Statement,
    canonical_program::{BodyKind, CallKind, lower_source},
    resource_program::{CallArg, CallDest, Operand, ResourceOp},
};

// Source declaration order deliberately interleaves ordinary and resource
// functions. Multiplication belongs to ordinary MIR, not the resource subset.
const SOURCE: &str = r#"
#[verified] #[total] fn rate(n:u64)->u64 ensures {result==0||result==73}
{if n==1{return n*73;}else{return 0;}}
#[verified] fn main()->u64 effects [Alloc] ensures {result==0||result==73}
{
    let mut v:Vec<u8>=vec_empty::<u8>();
    let ok:bool=vec_try_reserve(&mut v,1);
    if ok {} else {vec_drop(v);return 0;}
    let pushed:bool=vec_try_push(&mut v,42);
    if pushed {} else {vec_drop(v);return 0;}
    let count:u64=vec_len(&v);
    let code:u64=score(count);
    vec_drop(v);
    return code;
}
#[verified] #[total] fn score(n:u64)->u64 ensures {result==0||result==73}
{return rate(n);}
"#;
#[test]
fn exact_one_source_program_and_global_call_ids_without_admission() {
    let p = lower_source(SOURCE).unwrap();
    assert_eq!(p.source(), SOURCE);
    assert_eq!(p.entry_id(), 1);
    assert_eq!(
        p.functions()
            .iter()
            .map(|f| (f.id(), f.name(), f.body()))
            .collect::<Vec<_>>(),
        [
            (0, "rate", BodyKind::Pure { mir_index: 0 }),
            (1, "main", BodyKind::Resource),
            (2, "score", BodyKind::Pure { mir_index: 1 })
        ]
    );
    assert_eq!(p.pure_program().functions.len(), 2);
    assert!(p.resource_function(0).is_none() && p.resource_function(2).is_none());
    assert_eq!(p.pure_function_index(2), Some(1));
    assert_eq!(p.pure_function_index(1), None);
    let main = p.resource_function(1).unwrap();
    let boundary = p
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::ResourceToPure)
        .unwrap();
    assert_eq!((boundary.caller, boundary.callee), (1, 2));
    assert!(
        matches!(&main.blocks[boundary.block].ops[boundary.operation],ResourceOp::Call{callee:2,args,dest:CallDest::Scalar(_)} if matches!(args.as_slice(),[CallArg::Scalar(Operand::Local(_))]))
    );
    let ordinary = p
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::PureToPure)
        .unwrap();
    assert_eq!((ordinary.caller, ordinary.callee), (2, 0));
    assert!(
        matches!(&p.pure_program().functions[1].blocks[ordinary.block].statements[ordinary.operation],Statement::Call{function,..} if function=="rate")
    );
    assert!(
        main.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op, ResourceOp::Empty { .. }))
    );
    assert!(
        main.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op, ResourceOp::Drop { .. }))
    );
    p.check_reconstruction().unwrap();
    // Neither legacy graph may silently retry this mixed source.
    let parsed = rable_syntax::parse(SOURCE).unwrap();
    assert!(rable_mir::lower(&parsed).is_err());
    assert!(rable_mir::resource_program::lower_source(&parsed).is_err());
}
#[test]
fn rejects_disconnected_effect_erasure_bad_identity_and_incompatible_scalar_boundary() {
    for wrong in [
        SOURCE.replace("score(count)", "73"),
        SOURCE.replace("effects [Alloc]", "effects [Io]"),
        SOURCE.replace("#[verified] #[total] fn score", "#[verified] fn score"),
        SOURCE.replace("fn score(n:u64)", "fn score(n:u8)"),
        SOURCE.replace("fn score(n:u64)", "fn rate(n:u64)"),
        SOURCE.replace("return rate(n);", "return main();"),
        SOURCE.replace(
            "fn score(n:u64)->u64 ensures",
            "fn score(n:u64)->u64 requires {n==1} ensures",
        ),
        SOURCE.replace("vec_drop(v);\n    return code;", "return code;"),
        SOURCE.replace("score(count)", "score(&v)"),
    ] {
        assert_ne!(wrong, SOURCE);
        assert!(lower_source(&wrong).is_err(), "{wrong}");
    }
}

use rable_mir::resource_program::*;

const SOURCE: &str = r#"
#[verified] fn twice(n:u64)->u64
requires {n<=32}
ensures {result==n*2}
{ return n*2; }

#[verified] fn relay(v:Vec<u8>) -> Vec<u8> effects [Alloc]
ensures {proof_same_owner(result,old(v))}
ensures {proof_len(result)==proof_len(old(v)) && proof_cap(result)==proof_cap(old(v))}
ensures {forall i:u64 in 0..proof_len(old(v)) { proof_at(result,i)==proof_at(old(v),i) }}
{ return v; }

#[verified] fn inspect(v:&Vec<u8>)->u64 effects [Alloc]
ensures {result==proof_len(v)}
{ return vec_len(v); }

#[verified] fn invert(flag:bool)->bool ensures {result==!flag}
{ return !flag; }

#[verified] fn main()->u64 effects [Alloc]
ensures {result==0||result==2}
{
    let mut v:Vec<u8> = vec_empty::<u8>();
    let peer:Vec<u8> = vec_empty::<u8>();
    let ok:bool=vec_try_reserve(&mut v,1);
    let denied:bool=invert(ok);
    if denied { vec_drop(peer); vec_drop(v); return 0; }
    let pushed:bool=vec_try_push(&mut v,42);
    if pushed {} else { vec_drop(peer); vec_drop(v); return 0; }
    let w:Vec<u8> = relay(v);
    let length:u64=inspect(&w);
    let answer:u64=twice(length);
    vec_drop(w);
    vec_drop(peer);
    return answer;
}
"#;

fn project(source: &str) -> Result<CanonicalResourceBodies, Vec<rable_mir::Diagnostic>> {
    lower_canonical_resource_bodies(&rable_syntax::parse(source)?)
}
fn rejects(source: &str, message: &str) {
    let diagnostics = project(source).expect_err(source);
    assert!(
        diagnostics[0].message.contains(message),
        "expected {message}, got {:?}",
        diagnostics[0]
    );
}

#[test]
fn canonical_boundary_uses_actual_global_call_ids_without_fake_pure_bodies() {
    let p = project(SOURCE).unwrap();
    assert_eq!(p.len(), 5);
    assert_eq!(p.entry(), 4);
    assert_eq!(p.body(0), None);
    assert_eq!(p.body(3), None);
    let twice = p.pure_signature(0).unwrap();
    assert_eq!(twice.name(), "twice");
    assert_eq!(
        twice.params(),
        &[ResourceParam {
            local: 0,
            mode: ParamMode::Scalar(ScalarType::U64)
        }]
    );
    assert_eq!(twice.result(), ResultMode::Scalar(ScalarType::U64));
    let invert = p.pure_signature(3).unwrap();
    assert_eq!(invert.name(), "invert");
    assert_eq!(invert.result(), ResultMode::Scalar(ScalarType::Bool));
    assert!(p.pure_signature(1).is_none());
    assert_eq!(
        p.body(1).unwrap().return_origin,
        Some(ReturnOrigin::TransferParam(0))
    );
    assert_eq!(p.body(2).unwrap().params[0].mode, ParamMode::Share);
    assert!(p.body(5).is_none());
    assert!(p.pure_signature(5).is_none());

    let main = p.body(p.entry()).unwrap();
    let calls = main
        .blocks
        .iter()
        .flat_map(|b| &b.ops)
        .filter_map(|op| {
            if let ResourceOp::Call { callee, args, dest } = op {
                Some((*callee, args.as_slice(), *dest))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 4);
    assert!(matches!(
        calls[0],
        (3, [CallArg::Scalar(_)], CallDest::Scalar(_))
    ));
    assert!(matches!(
        calls[1],
        (1, [CallArg::Take(_)], CallDest::Owner(_))
    ));
    assert!(matches!(
        calls[2],
        (2, [CallArg::Share(_)], CallDest::Scalar(_))
    ));
    assert!(matches!(
        calls[3],
        (0, [CallArg::Scalar(_)], CallDest::Scalar(_))
    ));
    // The multiplication in twice is beyond the resource scalar reader.
    // It is intentionally not translated or assumed by this projection.
    assert!(lower_source(&rable_syntax::parse(SOURCE).unwrap()).is_err());
}

#[test]
fn canonical_boundary_keeps_old_resource_owner_flow_fail_closed() {
    rejects(
        &SOURCE.replace("vec_drop(peer);\n    return answer;", "return answer;"),
        "OutstandingOwner",
    );
    rejects(
        &SOURCE.replace("inspect(&w)", "inspect(&v)"),
        "use after move",
    );
    rejects(&SOURCE.replace("twice(length)", "twice(w)"), "scalar");
    rejects(
        &SOURCE.replace("let answer:u64", "let answer:bool"),
        "arity/result",
    );
}
#[test]
fn canonical_boundary_rejects_non_scalar_pure_packet_and_missing_effects() {
    rejects(
        &SOURCE.replace("fn twice(n:u64)", "fn twice(n:Vec<u8>)"),
        "scalar-only",
    );
    rejects(
        &SOURCE.replace("fn twice(n:u64)->u64", "fn twice(n:u64)->Vec<u8>"),
        "scalar-only",
    );
    rejects(
        &SOURCE.replace("fn main()->u64 effects [Alloc]", "fn main()->u64"),
        "resource entry",
    );
    rejects(
        &SOURCE.replace(
            "fn inspect(v:&Vec<u8>)->u64 effects [Alloc]",
            "fn inspect(v:&Vec<u8>)->u64",
        ),
        "scalar-only",
    );
    rejects(
        &SOURCE.replace("fn twice(n:u64)->u64", "fn twice(n:u64)->u64 effects [Io]"),
        "exactly effects",
    );
}
#[test]
fn canonical_all_resource_program_agrees_with_old_source_projection() {
    let source = r#"
#[verified] fn relay(v:Vec<u8>)->Vec<u8> effects [Alloc]
ensures {proof_same_owner(result,old(v))}
ensures {proof_len(result)==proof_len(old(v))}
{return v;}
#[verified] fn main()->u64 effects [Alloc] ensures {result==0}
{let v:Vec<u8> = vec_empty::<u8>(); let w:Vec<u8> = relay(v); vec_drop(w); return 0;}
"#;
    let ast = rable_syntax::parse(source).unwrap();
    let legacy = lower_source(&ast).unwrap();
    let canonical = lower_canonical_resource_bodies(&ast).unwrap();
    assert_eq!(legacy.entry, canonical.entry());
    assert_eq!(legacy.functions.len(), canonical.len());
    for (id, body) in legacy.functions.iter().enumerate() {
        assert_eq!(canonical.body(id), Some(body));
        assert!(canonical.pure_signature(id).is_none());
    }
    assert_eq!(
        check(&legacy).unwrap().functions[legacy.entry].peak_owners,
        1
    );
}

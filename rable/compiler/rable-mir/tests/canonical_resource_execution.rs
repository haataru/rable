use rable_mir::{
    canonical_program::{CallKind, lower_source},
    resource_execution::*,
    resource_program::{self as rp, ResourceOp, ScalarType},
};

// The graph interleaves source IDs, transfers a real owner through a
// resource call, borrows it through another, and calls two ordinary scalar
// helpers while independent owner slots are live. Structural plan only.
const SOURCE: &str = r#"
#[verified] #[total] fn score(n:u64)->u64 ensures {result==0||result==73}
{if n==1{return n*73;}else{return 0;}}

#[verified] fn relay(v:Vec<u8>) -> Vec<u8> effects [Alloc]
ensures {proof_same_owner(result,old(v))}
ensures {proof_len(result)==proof_len(old(v)) && proof_cap(result)==proof_cap(old(v))}
ensures {forall i:u64 in 0..proof_len(old(v)) { proof_at(result,i)==proof_at(old(v),i) }}
{ return v; }

#[verified] fn inspect(v:&Vec<u8>)->u64 effects [Alloc]
ensures {result==proof_len(v)}
{ return vec_len(v); }

#[verified] #[total] fn invert(flag:bool)->bool ensures {result==!flag}
{ return !flag; }

#[verified] fn main()->u64 effects [Alloc]
ensures {result==0||result==73}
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
    let answer:u64=score(length);
    vec_drop(w);
    vec_drop(peer);
    return answer;
}
"#;

#[test]
fn canonical_execution_plan_preserves_exact_roles_and_cross_domain_sites() {
    let source = lower_source(SOURCE).unwrap();
    let plan = lower_canonical(&source).unwrap();
    assert!(std::ptr::eq(plan.source(), &source));
    assert_eq!(plan.source().source(), SOURCE);
    assert_eq!(plan.entry(), 4);
    assert!(plan.frame(0).is_none());
    assert!(plan.frame(3).is_none());
    assert_eq!(
        plan.frames().map(|f| f.function).collect::<Vec<_>>(),
        [1, 2, 4]
    );

    let relay = plan.frame(1).unwrap();
    let [Parameter::Take(owner)] = relay.params.as_slice() else {
        panic!("relay Take role absent")
    };
    assert_eq!(
        relay.return_identity,
        Some(ReturnIdentity::TransferParam(*owner))
    );
    let inspect = plan.frame(2).unwrap();
    let [Parameter::Share(loan)] = inspect.params.as_slice() else {
        panic!("inspect Share role absent")
    };
    assert!(inspect.blocks.iter().any(|b| matches!(
        &b.exit, Exit::Close(CloseFrame { loans, .. }) if loans == &[LoanSlot::Shared(*loan)]
    )));

    let entry = plan.frame(plan.entry()).unwrap();
    let original = source.resource_function(plan.entry()).unwrap();
    assert_eq!(entry.blocks.len(), original.blocks.len());
    assert_eq!(entry.slots.len(), original.locals.len());
    let mut call_ids = Vec::new();
    for (block, (src, body)) in original.blocks.iter().zip(&entry.blocks).enumerate() {
        assert_eq!(src.ops.len(), body.instructions.len());
        for (operation, (src, lowered)) in src.ops.iter().zip(&body.instructions).enumerate() {
            match (src, lowered) {
                (ResourceOp::Call { callee, args, dest }, CanonicalInstruction::PureCall(call)) => {
                    call_ids.push(*callee);
                    assert_eq!(call.site.caller, plan.entry());
                    assert_eq!(call.site.callee, *callee);
                    assert_eq!(call.site.block, block);
                    assert_eq!(call.site.operation, operation);
                    assert_eq!(call.site.kind, CallKind::ResourceToPure);
                    let [rp::CallArg::Scalar(rp::Operand::Local(argument))] = args.as_slice()
                    else {
                        panic!("expected exact scalar local operand")
                    };
                    let [ScalarOperand::Slot(slot)] = call.args.as_slice() else {
                        panic!("expected planned scalar role")
                    };
                    assert_eq!(slot.index(), *argument);
                    assert_eq!(*dest, rp::CallDest::Scalar(call.dest.index()));
                    let ty = match callee {
                        3 => ScalarType::Bool,
                        0 => ScalarType::U64,
                        _ => panic!("unexpected ordinary target"),
                    };
                    assert_eq!(call.params, [ty]);
                    assert_eq!(call.result, ty);
                }
                (
                    ResourceOp::Call { callee, .. },
                    CanonicalInstruction::Resource(Instruction::Call(call)),
                ) => {
                    call_ids.push(*callee);
                    assert_eq!(call.callee, *callee);
                    match callee {
                        1 => {
                            assert!(matches!(
                                call.bindings.as_slice(),
                                [CallBinding::Take { .. }]
                            ));
                            assert!(matches!(
                                call.result,
                                CallResult::Owner {
                                    identity: CallIdentity::Transferred { .. },
                                    ..
                                }
                            ));
                        }
                        2 => {
                            assert!(matches!(
                                call.bindings.as_slice(),
                                [CallBinding::Share { .. }]
                            ));
                            assert!(matches!(call.result, CallResult::Scalar(_)));
                        }
                        _ => panic!("ordinary call leaked into resource instruction"),
                    }
                }
                (ResourceOp::Call { .. }, _) | (_, CanonicalInstruction::PureCall(_)) => {
                    panic!("source/planned call mismatch")
                }
                _ => {}
            }
        }
        // Every source exit retains its corresponding cleanup or control edge.
        assert!(match (src.exit, &body.exit) {
            (rp::ResourceExit::Goto(a), Exit::Goto(b)) => a == *b,
            (
                rp::ResourceExit::Branch {
                    then_block: a,
                    else_block: b,
                    ..
                },
                Exit::Branch {
                    then_block,
                    else_block,
                    ..
                },
            ) => a == *then_block && b == *else_block,
            (
                rp::ResourceExit::ReturnScalar(_),
                Exit::Close(CloseFrame {
                    result: ReturnValue::Scalar(_),
                    loans,
                }),
            ) => loans.is_empty(),
            _ => false,
        });
    }
    assert_eq!(call_ids, [3, 1, 2, 0]);
}

#[test]
fn canonical_execution_plan_rejects_bad_source_before_any_role_plan() {
    for invalid in [
        SOURCE.replace("inspect(&w)", "inspect(&v)"),
        SOURCE.replace("score(length)", "score(&w)"),
        SOURCE.replace("vec_drop(peer);\n    return answer;", "return answer;"),
        SOURCE.replace("#[verified] #[total] fn score", "#[verified] fn score"),
    ] {
        assert_ne!(invalid, SOURCE);
        assert!(lower_source(&invalid).is_err());
    }
    // Never convert the mixed source to a legacy ResourceProgram or a
    // regular ordinary whole-program proof on fallback.
    let parsed = rable_syntax::parse(SOURCE).unwrap();
    assert!(rp::lower_source(&parsed).is_err());
    assert!(rable_mir::lower(&parsed).is_err());
}

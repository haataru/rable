use rable_mir::resource_execution as ex;
use rable_mir::resource_program as rp;
const SOURCE: &str = r#"
#[verified] fn create()->Vec<u8> effects [Alloc]
ensures {proof_fresh_owner(result)}
{let v:Vec<u8>=vec_empty::<u8>();return v;}
#[verified] fn pass(v:Vec<u8>)->Vec<u8> effects [Alloc]
ensures {proof_same_owner(result,old(v))}
{ let w:Vec<u8>=v;return w; }
#[verified] fn reserve(v:&mut Vec<u8>,n:u64)->bool effects [Alloc]
ensures {true}
{let ok:bool=vec_try_reserve(v,n);return ok;}
#[verified] fn push(v:&mut Vec<u8>,x:u8)->bool effects [Alloc]
ensures {true}
{ return vec_try_push(v,x); }
#[verified] fn pair(a:&Vec<u8>,b:&Vec<u8>)->u64 effects [Alloc]
ensures {true}
{ let n:u64=vec_len(a);let m:u64=vec_len(b);return n+m; }
#[verified] fn byte(v:&Vec<u8>)->u8 effects [Alloc]
ensures {true}
{ return vec_at(v,0); }
#[verified] fn main()->bool effects [Alloc] ensures {true}
{
 let mut v:Vec<u8>=create();
 let success:bool=reserve(&mut v,1);
 if !success {vec_drop(v);return false;}
 let ok:bool=push(&mut v,7);
 if !ok {vec_drop(v);return false;}
 let w:Vec<u8>=pass(v);
 let sum:u64=pair(&w,&w);
 let x:u8=byte(&w);
 let good:bool=sum==2 && x==7;
 vec_drop(w);
 return good;
}
"#;

fn source() -> rp::ResourceProgram {
    rp::lower_source(&rable_syntax::parse(SOURCE).unwrap()).unwrap()
}
fn calls(frame: &ex::FramePlan) -> Vec<&ex::Call> {
    frame
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|op| match op {
            ex::Instruction::Call(c) => Some(c),
            _ => None,
        })
        .collect()
}
#[test]
fn exact_graph_identity_and_topology_preserved() {
    let source = source();
    let plan = ex::lower(&source).unwrap();
    assert_eq!(plan.source(), &source);
    assert_eq!(plan.entry(), source.entry);
    assert_eq!(plan.bounds(), rp::check(&source).unwrap().functions);
    assert_eq!(plan.frames().len(), source.functions.len());
    for (frame, f) in plan.frames().iter().zip(&source.functions) {
        assert_eq!(frame.entry, f.entry);
        assert_eq!(frame.slots.len(), f.locals.len());
        assert_eq!(frame.blocks.len(), f.blocks.len());
        for (i, slot) in frame.slots.iter().enumerate() {
            match (slot, f.locals[i].kind) {
                (ex::FrameSlot::Scalar { slot, ty, mutable }, rp::LocalKind::Scalar(kind)) => {
                    assert_eq!((*ty, *mutable), (kind, f.locals[i].mutable));
                    assert_eq!(slot.index(), i);
                }
                (ex::FrameSlot::Owner { slot, mutable }, rp::LocalKind::Owner) => {
                    assert_eq!(*mutable, f.locals[i].mutable);
                    assert_eq!(slot.index(), i);
                }
                (ex::FrameSlot::Shared(slot), rp::LocalKind::Shared) => assert_eq!(slot.index(), i),
                (ex::FrameSlot::Exclusive(slot), rp::LocalKind::Exclusive) => {
                    assert_eq!(slot.index(), i)
                }
                _ => panic!("role mismatch"),
            }
        }
        for (block, src) in frame.blocks.iter().zip(&f.blocks) {
            assert_eq!(block.instructions.len(), src.ops.len());
            match (&block.exit, src.exit) {
                (ex::Exit::Goto(a), rp::ResourceExit::Goto(b)) => assert_eq!(*a, b),
                (
                    ex::Exit::Branch {
                        then_block,
                        else_block,
                        ..
                    },
                    rp::ResourceExit::Branch {
                        then_block: a,
                        else_block: b,
                        ..
                    },
                ) => assert_eq!((*then_block, *else_block), (a, b)),
                (
                    ex::Exit::Close(_),
                    rp::ResourceExit::ReturnUnit
                    | rp::ResourceExit::ReturnScalar(_)
                    | rp::ResourceExit::ReturnOwner(_),
                ) => (),
                _ => panic!("edge mismatch"),
            }
        }
    }
}
#[test]
fn private_call_packets_bind_actual_formal_and_return_identity() {
    use ex::{CallBinding as B, CallIdentity as I, CallResult as R, Instruction as Op};
    let plan = ex::lower(&source()).unwrap();
    let main = &plan.frames()[plan.entry()];
    let calls = calls(main);
    let R::Owner {
        dest: v,
        identity: I::Fresh,
    } = calls[0].result
    else {
        panic!()
    };
    assert_eq!(calls[0].callee, 0);
    assert!(
        matches!(calls[1].bindings.as_slice(),[B::Mut{actual,formal},B::Copy{actual:ex::ScalarOperand::U64(1),formal:scalar}] if *actual==v&&formal.index()==0&&scalar.index()==1)
    );
    assert!(
        matches!(calls[2].bindings.as_slice(),[B::Mut{actual,formal},B::Copy{actual:ex::ScalarOperand::U8(7),..}] if *actual==v&&formal.index()==0)
    );
    let R::Owner {
        dest: w,
        identity: I::Transferred { actual, formal },
    } = calls[3].result
    else {
        panic!()
    };
    assert_eq!((actual, formal.index()), (v, 0));
    assert!(
        matches!(calls[3].bindings.as_slice(),[B::Take{actual,formal}] if *actual==v&&formal.index()==0)
    );
    assert_ne!(v, w);
    assert!(
        matches!(calls[4].bindings.as_slice(),[B::Share{actual:a,formal:fa},B::Share{actual:b,formal:fb}] if *a==w&&*b==w&&fa.index()==0&&fb.index()==1)
    );
    assert!(
        matches!(calls[5].bindings.as_slice(),[B::Share{actual,formal}] if *actual==w&&formal.index()==0)
    );
    let retire = main
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|op| match op {
            Op::Retire { owner } => Some(*owner),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(retire.iter().filter(|&&slot| slot == v).count(), 2);
    assert_eq!(retire.iter().filter(|&&slot| slot == w).count(), 1);
    assert_eq!(plan.bounds()[plan.entry()].peak_owners, 1);
}
#[test]
fn borrowed_primitives_and_normal_frame_close_have_exact_roles() {
    use ex::{
        Exit, Instruction as Op, LoanSlot as L, ReadAccess as R, ReturnValue as V, WriteAccess as W,
    };
    let plan = ex::lower(&source()).unwrap();
    let f = &plan.frames();
    assert!(matches!(f[0].blocks[0].instructions.as_slice(),[Op::Create{dest}] if dest.index()==0));
    assert!(
        matches!(f[0].blocks[0].exit,Exit::Close(ex::CloseFrame{result:V::Owner{identity:ex::ReturnIdentity::Fresh,..},ref loans})if loans.is_empty())
    );
    assert!(
        matches!(f[1].blocks[0].instructions.as_slice(),[Op::Transfer{source,dest}] if source.index()==0&&dest.index()==1)
    );
    assert!(
        matches!(f[1].blocks[0].exit,Exit::Close(ex::CloseFrame{result:V::Owner{owner,identity:ex::ReturnIdentity::TransferParam(param)},ref loans})if owner.index()==1&&param.index()==0&&loans.is_empty())
    );
    assert!(
        matches!(f[2].blocks[0].instructions.as_slice(),[Op::ReserveTo{owner:W::Exclusive(slot),capacity:ex::ScalarOperand::Slot(n),..}] if slot.index()==0&&n.index()==1)
    );
    assert!(
        matches!(&f[2].blocks[0].exit,Exit::Close(ex::CloseFrame{loans,..}) if matches!(loans.as_slice(),[L::Exclusive(slot)] if slot.index()==0))
    );
    assert!(
        matches!(f[3].blocks[0].instructions.as_slice(),[Op::Push{owner:W::Exclusive(slot),..}] if slot.index()==0)
    );
    assert!(
        matches!(&f[4].blocks[0].instructions[..2],[Op::Len{owner:R::Shared(a),..},Op::Len{owner:R::Shared(b),..}] if a.index()==0&&b.index()==1)
    );
    assert!(
        matches!(&f[4].blocks[0].exit,Exit::Close(ex::CloseFrame{loans,..}) if matches!(loans.as_slice(),[L::Shared(a),L::Shared(b)] if a.index()==0&&b.index()==1))
    );
    assert!(
        matches!(f[5].blocks[0].instructions.as_slice(),[Op::At{owner:R::Shared(slot),index:ex::ScalarOperand::U64(0),..}] if slot.index()==0)
    );
}
#[test]
fn dead_graph_is_preserved_and_still_structurally_checked() {
    let mut p = source();
    let main = &mut p.functions[p.entry];
    let id = main.locals.len();
    main.locals.push(rp::ResourceLocal {
        kind: rp::LocalKind::Scalar(rp::ScalarType::Bool),
        mutable: false,
    });
    main.blocks.push(rp::ResourceBlock {
        ops: vec![rp::ResourceOp::Assign {
            dest: id,
            value: rp::Operand::Bool(false),
        }],
        exit: rp::ResourceExit::ReturnScalar(rp::Operand::Local(id)),
    });
    let plan = ex::lower(&p).unwrap();
    assert!(
        matches!(plan.frames()[p.entry].blocks.last().unwrap().instructions.as_slice(),[ex::Instruction::Copy{dest,value:ex::ScalarOperand::Bool(false)}] if dest.index()==id)
    );
    p.functions[p.entry].blocks.last_mut().unwrap().ops[0] = rp::ResourceOp::Empty { owner: id };
    let issue = rp::check(&p).unwrap_err();
    assert_eq!(ex::lower(&p).unwrap_err(), issue);
}
#[test]
fn rejected_alias_and_false_provenance_never_make_plan() {
    let mut p = source();
    // A formerly shared pair now requests an exclusive loan of the same
    // owner used by the first shared argument. Its type is exact but its
    // caller alias is not admissible.
    p.functions[4].params[1].mode = rp::ParamMode::Mut;
    p.functions[4].locals[1].kind = rp::LocalKind::Exclusive;
    let (main, entry) = (&mut p.functions, p.entry);
    let op = main[entry]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find(|op| matches!(op, rp::ResourceOp::Call { callee: 4, .. }))
        .unwrap();
    let rp::ResourceOp::Call { args, .. } = op else {
        panic!()
    };
    let rp::CallArg::Share(id) = args[1] else {
        panic!()
    };
    args[1] = rp::CallArg::Mut(id);
    main[entry].locals[id].mutable = true;
    assert_eq!(ex::lower(&p).unwrap_err().issue, rp::Issue::Alias);
    let mut p = source();
    p.functions[1].return_origin = Some(rp::ReturnOrigin::Fresh);
    assert_eq!(ex::lower(&p).unwrap_err().issue, rp::Issue::InvalidOrigin);
}

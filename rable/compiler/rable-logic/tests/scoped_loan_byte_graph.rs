//! Independent full source-to-packed-byte scoped owner loan histories. No
//! native admission or host allocation. Literal payloads are explicit.
use rable_logic::{
    ByteSequenceEvent, ComposedByteCompletion, ComposedByteEvent, ComposedByteOwner,
    ComposedByteReturn, ComposedByteStep, LoanBinding, LoanPlace, PackedSequenceCopy,
    ScopedByteArgument, SequenceByteError, SequenceByteSnapshot, SequenceModuleSite, SequenceSite,
    TypedByteOwnerSnapshot, evaluate_scoped_loan_byte_graph, prepare_composed_byte_graph,
    prepare_composed_text_graph, prepare_native_sequence_layout, prepare_scoped_loan_byte_graph,
    verify_sequence_module,
};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, Value},
};
use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleLoanBinding,
    ModuleLoanPlace, ModuleResult, ModuleSite, ModuleSnapshot, Snapshot, TypedValue, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
// Three independent positive allocation decisions. Main's initialized peer
// may have zero or one byte and must remain exact while a different owner is
// borrowed three times, with a Copy argument interleaved at the exclusive call.
const SCALAR: &str = r#"
#[verified] fn first(v:&Vec<i16>)->i16 effects [Alloc]
ensures{result==-32768}
{let item:i16=vec_at(v,0);return item;}
#[verified] fn append(v:&mut Vec<i16>, item:i16)->bool effects [Alloc]
ensures{result==true || result==false}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let added:bool=vec_try_push(v,item);return added;} else {return false;}
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==0 || result==1 || result==2}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 0;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(values);return 99;}
 let mut peer:Vec<u8>=vec_empty::<u8>();
 let peer_ready:bool=vec_try_reserve(&mut peer,1);
 if peer_ready {let p:bool=vec_try_push(&mut peer,7);} else {}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(values);vec_drop(peer);if changed {return 2;} else {return 1;}
}
"#;
// Distinct same-width nominal types, actual nonempty Shared prefix, one
// Exclusive append, and an owning Take returned through a nested Shared
// loan of that independently owned packet (never a forwarded formal loan).
const MIXED: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn inspect(packet:&Vec<i16>)->u64 effects [Alloc]
ensures{result==0}
{let count:u64=vec_len(packet);return count;}
#[verified] fn mixed(left:&Vec<Reading>,right:&mut Vec<Limit>,packet:Vec<i16>)->Vec<i16> effects [Alloc]
ensures{proof_same_owner(result,old(packet))}
ensures{proof_cap(result)==proof_cap(old(packet)) && proof_prefix(result)==proof_prefix(old(packet))}
{
 let count:u64=inspect(&packet);
 let row:Reading=vec_at(left,0);
 let ready:bool=vec_try_reserve(right,1);
 if ready {
   let value:Limit=new Limit{code:7,present:false,value:32767};
   let added:bool=vec_try_push(right,value);
 } else {}
 return packet;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut readings:Vec<Reading>=vec_empty::<Reading>();
 let ready:bool=vec_try_reserve(&mut readings,1);
 if ready {} else {vec_drop(readings);return 17;}
 let value:Reading=new Reading{code:173,present:true,value:-32768};
 let added:bool=vec_try_push(&mut readings,value);
 if added {} else {vec_drop(readings);return 99;}
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let packet:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let returned:Vec<i16>=mixed(&readings,&mut limits,packet);
 let count:u64=vec_len(&limits);
 vec_drop(returned);vec_drop(readings);vec_drop(limits);vec_drop(peer);return 42;
}
"#;
// Nested exclusive loan of an ordinary locally owned temporary, while
// outer Shared of a nonempty different owner and root peer stay suspended.
// A Unit-returning callee must restore the temporary before its caller reads.
const NESTED: &str = r#"
#[verified] fn fill(local:&mut Vec<u16>) effects [Alloc] ensures{true}
{
 let ready:bool=vec_try_reserve(local,1);
 if ready {let pushed:bool=vec_try_push(local,65535);} else {}
 return;
}
#[verified] fn inspect(v:&Vec<i16>)->u64 effects [Alloc] ensures{result==0 || result==1}
{
 let mut temporary:Vec<u16>=vec_empty::<u16>();
 fill(&mut temporary);
 let n:u64=vec_len(&temporary);
 let first:i16=vec_at(v,0);
 vec_drop(temporary);return n;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==0 || result==42}
{
 let mut first:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut first,1);
 if ready {} else {vec_drop(peer);vec_drop(first);return 0;}
 let added:bool=vec_try_push(&mut first,-32768);
 if added {} else {vec_drop(peer);vec_drop(first);return 99;}
 let answer:u64=inspect(&first);
 vec_drop(peer);vec_drop(first);return 42;
}
"#;
fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn site(s: ModuleSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: s.function,
        activation: s.activation,
        site: SequenceSite {
            block: s.block,
            op: s.op,
        },
    }
}
fn bytes(v: &Value) -> Vec<u8> {
    match v {
        Value::Bool(v) => vec![u8::from(*v)],
        Value::U8(v) => vec![*v],
        Value::U64(v) => v.to_le_bytes().to_vec(),
        Value::U16(u16::MAX) => vec![255, 255],
        Value::I16(i16::MIN) => vec![0, 128],
        Value::I16(i16::MAX) => vec![255, 127],
        Value::Record { name, fields }
            if name == "Reading"
                && fields == &[Value::U8(173), Value::Bool(true), Value::I16(i16::MIN)] =>
        {
            vec![173, 1, 0, 128]
        }
        Value::Record { name, fields }
            if name == "Limit"
                && fields == &[Value::U8(7), Value::Bool(false), Value::I16(i16::MAX)] =>
        {
            vec![7, 0, 255, 127]
        }
        other => panic!("unexpected literal {other:?}"),
    }
}
fn width(module: &ir::SequenceModule, shape: usize) -> u64 {
    match &module.shapes[shape] {
        Ty::I16 | Ty::U16 => 2,
        Ty::U8 => 1,
        Ty::Record { name, .. } if name == "Reading" || name == "Limit" => 4,
        other => panic!("unexpected owner shape {other:?}"),
    }
}
fn copy(v: &TypedValue) -> PackedSequenceCopy {
    PackedSequenceCopy {
        shape: v.shape,
        bytes: bytes(&v.value),
    }
}
fn snapshot(module: &ir::SequenceModule, s: &Snapshot) -> TypedByteOwnerSnapshot {
    assert_eq!(s.flavor, ir::OwnerFlavor::Vector);
    TypedByteOwnerSnapshot {
        local: s.local,
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        byte_capacity: s.capacity * width(module, s.shape),
        initialized: s.initialized.iter().flat_map(bytes).collect(),
    }
}
fn owner(module: &ir::SequenceModule, s: &ModuleSnapshot) -> ComposedByteOwner {
    ComposedByteOwner {
        function: s.function,
        activation: s.activation,
        owner: snapshot(module, &s.owner),
    }
}
fn live(module: &ir::SequenceModule, snapshots: &[ModuleSnapshot]) -> Vec<ComposedByteOwner> {
    let mut actual = snapshots
        .iter()
        .map(|s| owner(module, s))
        .collect::<Vec<_>>();
    actual.sort_by_key(|s| (s.activation, s.function, s.owner.local));
    actual
}
fn args(module: &ir::SequenceModule, arguments: &[ModuleArgument]) -> Vec<ScopedByteArgument> {
    arguments
        .iter()
        .map(|a| match a {
            ModuleArgument::Copy(v) => ScopedByteArgument::Copy(copy(v)),
            ModuleArgument::Take(s) => ScopedByteArgument::Take(snapshot(module, s)),
            ModuleArgument::Share(s) => ScopedByteArgument::Share(snapshot(module, s)),
            ModuleArgument::Mut(s) => ScopedByteArgument::Mut(snapshot(module, s)),
        })
        .collect()
}
fn binding(b: ModuleLoanBinding) -> LoanBinding {
    let place = |p: ModuleLoanPlace| LoanPlace {
        function: p.function,
        activation: p.activation,
        local: p.local,
    };
    LoanBinding {
        lender: place(b.lender),
        holder: place(b.holder),
        mode: b.mode,
        shape: b.shape,
        identity: b.identity.generation(),
    }
}
fn result(module: &ir::SequenceModule, v: &ModuleResult) -> ComposedByteReturn {
    match v {
        ModuleResult::Unit => ComposedByteReturn::Unit,
        ModuleResult::Copy(v) => ComposedByteReturn::Copy(copy(v)),
        ModuleResult::Owner(o) => ComposedByteReturn::Owner(snapshot(module, o)),
    }
}
fn event(module: &ir::SequenceModule, event: &ModuleEvent) -> ComposedByteEvent {
    use ByteSequenceEvent as E;
    match event {
        ModuleEvent::Enter { caller, arguments } => ComposedByteEvent::ScopedEnter {
            caller: caller.map(site),
            arguments: args(module, arguments),
        },
        ModuleEvent::Call {
            callee,
            callee_activation,
            arguments,
            dest,
        } => ComposedByteEvent::ScopedCall {
            callee: *callee,
            callee_activation: *callee_activation,
            arguments: args(module, arguments),
            dest: *dest,
        },
        ModuleEvent::LoanStart { binding: b, before } => ComposedByteEvent::LoanStart {
            binding: binding(*b),
            before: snapshot(module, before),
        },
        ModuleEvent::LoanEnd { binding: b, after } => ComposedByteEvent::LoanEnd {
            binding: binding(*b),
            after: snapshot(module, after),
        },
        ModuleEvent::Return {
            caller,
            arguments,
            value,
            relation_holds,
        } => {
            assert!(*relation_holds);
            ComposedByteEvent::ScopedReturn {
                caller: caller.map(site),
                arguments: args(module, arguments),
                value: result(module, value),
            }
        }
        ModuleEvent::Resume {
            callee_activation,
            dest,
            value,
        } => ComposedByteEvent::ScopedResume {
            callee_activation: *callee_activation,
            dest: *dest,
            value: result(module, value),
        },
        ModuleEvent::Operation(op) => ComposedByteEvent::Operation(match op {
            Event::Copy { dest, value } => E::Copy {
                dest: *dest,
                value: copy(value),
            },
            Event::Project {
                source,
                field,
                dest,
                value,
            } => E::Project {
                source: *source,
                field: *field,
                dest: *dest,
                value: copy(value),
            },
            Event::Empty { owner } => E::Empty { owner: *owner },
            Event::Reserve {
                owner,
                target,
                response,
                success,
            } => E::Reserve {
                owner: *owner,
                target: *target,
                response: *response,
                success: *success,
            },
            Event::Push {
                owner,
                value,
                success,
            } => E::Push {
                owner: *owner,
                value: copy(value),
                success: *success,
            },
            Event::At {
                owner,
                index,
                dest,
                value,
            } => E::At {
                owner: *owner,
                index: *index,
                dest: *dest,
                value: copy(value),
            },
            Event::Len {
                owner,
                dest,
                length,
            } => E::Len {
                owner: *owner,
                dest: *dest,
                length: *length,
            },
            Event::Move { source, dest, id } => E::Move {
                source: *source,
                dest: *dest,
                identity: id.generation(),
            },
            Event::Drop { retired } => {
                let typed = snapshot(module, retired);
                E::Drop {
                    retired: SequenceByteSnapshot {
                        local: typed.local,
                        identity: typed.identity,
                        shape: typed.shape,
                        byte_capacity: typed.byte_capacity,
                        initialized: typed.initialized,
                    },
                }
            }
            _ => panic!("unsupported literal fixture operation {op:?}"),
        }),
        _ => panic!("unsupported literal fixture event {event:?}"),
    }
}

fn compare(source: &str, k: usize, paths: usize, expected: impl Fn(&[R]) -> u8) {
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
    assert!(prepare_composed_text_graph(&proof).is_err());
    let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
    assert!(std::ptr::eq(graph.verified_module(), &proof));
    assert_eq!(graph.max_growth_responses(), k);
    assert_eq!(proof.normal_paths(), paths);
    for len in 0..=k {
        for mask in 0..(1usize << len) {
            let schedule = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let source = run_module(&module, &schedule, ir::MAX_WORK as u64).unwrap();
            let byte = evaluate_scoped_loan_byte_graph(&graph, &schedule);
            assert_eq!(byte.responses_consumed, source.reserves_consumed);
            assert_eq!(
                byte.unused_responses,
                schedule.len() - source.reserves_consumed
            );
            assert_eq!(byte.live, live(&module, &source.live));
            let steps = source
                .steps
                .iter()
                .map(|s| ComposedByteStep {
                    site: site(s.site),
                    event: event(&module, &s.event),
                    live: live(&module, &s.live),
                })
                .collect::<Vec<_>>();
            assert_eq!(byte.steps, steps);
            match source.completion {
                ModuleCompletion::Returned(Some(Value::U8(status))) => {
                    assert_eq!(status, expected(&schedule));
                    assert_eq!(byte.completion, ComposedByteCompletion::Returned(status));
                    assert!(byte.live.is_empty());
                    let starts = byte
                        .steps
                        .iter()
                        .filter(|s| matches!(s.event, ComposedByteEvent::LoanStart { .. }))
                        .count();
                    let ends = byte
                        .steps
                        .iter()
                        .filter(|s| matches!(s.event, ComposedByteEvent::LoanEnd { .. }))
                        .count();
                    assert_eq!(starts, ends);
                    for row in &byte.steps {
                        let unique = row
                            .live
                            .iter()
                            .map(|o| o.owner.identity)
                            .collect::<std::collections::BTreeSet<_>>();
                        assert_eq!(unique.len(), row.live.len());
                        if let ComposedByteEvent::LoanStart { binding: b, before } = &row.event {
                            assert!(!row.live.iter().any(|o| o.activation == b.lender.activation
                                && o.function == b.lender.function
                                && o.owner.local == b.lender.local));
                            assert!(row.live.iter().any(|o| o.activation == b.holder.activation
                                && o.function == b.holder.function
                                && o.owner.local == b.holder.local
                                && o.owner.identity == before.identity
                                && o.owner.initialized == before.initialized));
                        } else if let ComposedByteEvent::LoanEnd { binding: b, after } = &row.event
                        {
                            assert!(!row.live.iter().any(|o| o.activation == b.holder.activation
                                && o.function == b.holder.function
                                && o.owner.local == b.holder.local));
                            assert!(row.live.iter().any(|o| o.activation == b.lender.activation
                                && o.function == b.lender.function
                                && o.owner == *after));
                        }
                    }
                }
                ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                    assert!(len < k);
                    assert!(matches!(
                        byte.completion,
                        ComposedByteCompletion::Stopped {
                            error: SequenceByteError::MissingResponse,
                            ..
                        }
                    ));
                }
                other => panic!("unexpected reference completion {other:?}"),
            }
        }
    }
    assert!(matches!(
        evaluate_scoped_loan_byte_graph(&graph, &vec![R::Denied; k + 1]).completion,
        ComposedByteCompletion::Stopped {
            error: SequenceByteError::OutsideProfile,
            ..
        }
    ));
}
#[test]
fn shared_exclusive_shared_with_copy_argument_and_peer_all_histories() {
    compare(SCALAR, 3, 5, |s| {
        if s[0] == R::Denied {
            0
        } else if s[2] == R::Available {
            2
        } else {
            1
        }
    });
}
#[test]
fn mixed_nominals_take_loan_return_and_suspended_peer_all_histories() {
    compare(MIXED, 2, 3, |s| if s[0] == R::Denied { 17 } else { 42 });
}
#[test]
fn nested_local_exclusive_under_shared_and_unit_restore_all_histories() {
    compare(NESTED, 2, 3, |s| if s[0] == R::Denied { 0 } else { 42 });
}

#[test]
fn scoped_profile_declines_mutation_text_and_false_or_forged_source() {
    // Successful ordinary source proof does not authorize mutation in the
    // scoped-loan byte representation, even after the loan has ended.
    let mutation = SCALAR.replace(
        "let n:u64=vec_len(&values);",
        "match vec_try_pop(&mut values){Option::<i16>::Some(popped)=>{},Option::<i16>::None=>{},}",
    );
    let proof = verify_sequence_module(&lower(&mutation)).unwrap();
    assert!(prepare_scoped_loan_byte_graph(&proof).is_err());
    let wrong = SCALAR.replace("ensures{result==-32768}", "ensures{result==0}");
    assert!(verify_sequence_module(&lower(&wrong)).is_err());
    let mut module = lower(MIXED);
    let entry = module.entry;
    let args = module.functions[entry]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find_map(|op| match op {
            ir::Op::Call { args, .. } => Some(args),
            _ => None,
        })
        .unwrap();
    let ir::CallArg::Share(local) = args[0] else {
        panic!("expected shared role");
    };
    args[0] = ir::CallArg::Mut(local);
    assert!(verify_sequence_module(&module).is_err());
    assert!(run_module(&module, &[R::Available; 2], ir::MAX_WORK as u64).is_err());
    let text = r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
      {let raw:Vec<u8>=vec_empty::<u8>();match string_try_from_utf8(raw){
        Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);return 42;},
        Result::<String,Vec<u8>>::Err(v)=>{vec_drop(v);return 99;},
      }}"#;
    let proof = verify_sequence_module(&lower(text)).unwrap();
    assert!(prepare_scoped_loan_byte_graph(&proof).is_err());
}

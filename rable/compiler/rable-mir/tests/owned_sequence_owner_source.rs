use rable_mir::owned_sequence::*;

fn lower(text: &str) -> Result<SequenceModule, Vec<rable_syntax::Diagnostic>> {
    lower_module(&rable_syntax::parse(text)?)
}
fn rejects(text: &str, needle: &str) {
    let diagnostics = lower(text).unwrap_err();
    assert!(
        diagnostics.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {diagnostics:?} for {text}"
    );
}

const RECORD: &str = r#"
struct Sample<T,const N:u64>{tick:u64,reading:T,tags:[u8;N]}
#[verified] fn append(input:Vec<Sample<i16,const 2>>,item:Sample<i16,const 2>)->Vec<Sample<i16,const 2>> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{
 (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_prefix(old(input))) ||
 (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_append(proof_prefix(old(input)),item))
}
{
 let mut buffer:Vec<Sample<i16,const 2>>=input;
 let added:bool=vec_try_push(&mut buffer,item);
 return buffer;
}
#[verified] fn factory(item:Sample<i16,const 2>)->Vec<Sample<i16,const 2>> effects [Alloc]
ensures{proof_fresh_owner(result)}
ensures{(proof_cap(result)==0 && proof_prefix(result)==[]) || (proof_cap(result)==1 && proof_prefix(result)==[item])}
{
 let mut fresh:Vec<Sample<i16,const 2>>=vec_empty::<Sample<i16,const 2>>();
 let ok:bool=vec_try_reserve(&mut fresh,1);
 if ok {let added:bool=vec_try_push(&mut fresh,item);} else {}
 return fresh;
}
#[verified] fn relay(input:Vec<Sample<i16,const 2>>,item:Sample<i16,const 2>)->Vec<Sample<i16,const 2>> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{
 (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_prefix(old(input))) ||
 (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_append(proof_prefix(old(input)),item))
}
{
 let changed:Vec<Sample<i16,const 2>>=append(input,item);
 return changed;
}
#[verified] fn main()->Sample<i16,const 2> effects [Alloc]
ensures{result==new Sample<i16,const 2>{tick:7,reading:-3,tags:[1,255]} || result==new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]}}
{
 let anchor:Vec<u8>=vec_empty::<u8>();
 let value:Sample<i16,const 2>=new Sample<i16,const 2>{tick:7,reading:-3,tags:[1,255]};
 let seed:Vec<Sample<i16,const 2>>=factory(value);
 let mut output:Vec<Sample<i16,const 2>>=relay(seed,value);
 vec_drop(anchor);
 match vec_try_pop(&mut output){
  Option::<Sample<i16,const 2>>::Some(previous)=>{vec_drop(output);return previous;},
  Option::<Sample<i16,const 2>>::None=>{vec_drop(output);return new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]};},
 }
}
"#;

#[test]
fn exact_owner_signature_packets_and_complete_entry_snapshot_contract() {
    let module = lower(RECORD).unwrap();
    let append = &module.functions[0];
    let FunctionResult::Owner(owner_type) = append.result else {
        panic!()
    };
    assert_eq!(
        append.locals[append.params[0]],
        LocalDecl {
            kind: LocalKind::Owner(owner_type),
            mutable: false
        }
    );
    assert_eq!(
        append.locals[append.params[1]],
        LocalDecl {
            kind: LocalKind::Value(owner_type.shape),
            mutable: false
        }
    );
    let ReturnRelation::Owner(rel) = &append.returns else {
        panic!()
    };
    assert_eq!(rel.origin, OwnerOrigin::TransferParam(append.params[0]));
    assert_eq!(
        rel.states,
        [
            OwnerState {
                capacity: CapacityTerm::OldCapacity(0),
                prefix: PrefixTerm::OldPrefix(0)
            },
            OwnerState {
                capacity: CapacityTerm::OldCapacity(0),
                prefix: PrefixTerm::Append {
                    owner_param: 0,
                    value: CopyTerm::Param(1)
                }
            },
        ]
    );
    assert!(matches!(
        append.blocks[0].ops[0],
        Op::Move { source: 0, .. }
    ));
    assert!(matches!(append.blocks[0].exit, Exit::ReturnOwner(_)));
    let factory = &module.functions[1];
    let ReturnRelation::Owner(rel) = &factory.returns else {
        panic!()
    };
    assert_eq!(rel.origin, OwnerOrigin::Fresh);
    assert_eq!(
        rel.states[1].prefix,
        PrefixTerm::Literal(vec![CopyTerm::Param(0)])
    );
    let relay = &module.functions[2];
    assert!(
        matches!(relay.blocks[0].ops.as_slice(), [Op::Call { callee: 0, args, dest: CallDest::Owner(result) }]
        if *args == [CallArg::Take(relay.params[0]), CallArg::Copy(Operand::Local(relay.params[1]))]
        && relay.blocks[0].exit == Exit::ReturnOwner(*result))
    );
    assert_eq!(check_module(&module).unwrap().peak_owners, 2);
    // Staged proof/reference compatibility guard remains until owner
    // transfer is implemented in both layers.
    assert_eq!(
        check_copy_module(&module).unwrap_err().issue,
        Issue::UnsupportedOwnerTransfer
    );
}

const MULTI: &str = r#"
#[verified] fn keep(left:Vec<i16>,right:Vec<i16>)->Vec<i16> effects [Alloc]
ensures{proof_same_owner(result,old(right))}
ensures{proof_cap(result)==proof_cap(old(right)) && proof_prefix(result)==proof_prefix(old(right))}
{ vec_drop(left);return right; }
#[verified] fn retire(peer:Vec<[u8;0]>) effects [Alloc] ensures{true}
{ vec_drop(peer);return; }
#[verified] fn main() effects [Alloc] ensures{true}
{
 let left:Vec<i16>=vec_empty::<i16>();
 let right:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<[u8;0]>=vec_empty::<[u8;0]>();
 let result_owner:Vec<i16>=keep(left,right);
 retire(peer);
 vec_drop(result_owner);
 return;
}
"#;

#[test]
fn multiple_owned_actuals_and_unit_take() {
    let p = lower(MULTI).unwrap();
    let main = &p.functions[p.entry];
    assert!(
        matches!(&main.blocks[0].ops[3], Op::Call { callee: 0, args, dest: CallDest::Owner(3) } if *args == [CallArg::Take(0),CallArg::Take(1)])
    );
    assert!(
        matches!(&main.blocks[0].ops[4], Op::Call { callee: 1, args, dest: CallDest::Unit } if *args == [CallArg::Take(2)])
    );
    assert_eq!(check_module(&p).unwrap().peak_owners, 3);
    rejects(
        &MULTI.replace("keep(left,right)", "keep(left,left)"),
        "call resource actuals must be distinct",
    );
    rejects(
        &MULTI.replace("retire(peer);", "retire(peer);vec_drop(peer);"),
        "use after move",
    );
    rejects(
        &MULTI.replace("vec_drop(left);return right;", "return right;"),
        "OutstandingOwner",
    );
    rejects(
        &MULTI.replace("return right;", "return left;"),
        "use after move",
    );
    rejects(
        &MULTI.replace("return right;", "return vec_empty::<i16>();"),
        "expected direct local",
    );
    rejects(
        &MULTI
            .replace("input:Vec<i16>", "input:Vec<u16>")
            .replace("right:Vec<i16>", "right:Vec<u16>"),
        "old owner parameter must have exact",
    );
}

#[test]
fn exact_owner_contract_grammar_never_erases_missing_or_extra_facts() {
    rejects(
        &MULTI.replace("ensures{proof_same_owner(result,old(right))}", ""),
        "exactly two ensures",
    );
    rejects(
        &MULTI.replace(
            "ensures{proof_same_owner(result,old(right))}",
            "ensures{true}",
        ),
        "owner identity ensures",
    );
    rejects(
        &MULTI.replace(
            "proof_same_owner(result,old(right))",
            "proof_same_owner(result,right)",
        ),
        "old(owner_parameter)",
    );
    rejects(
        &MULTI.replace(
            "proof_same_owner(result,old(right))",
            "proof_fresh_owner(result)",
        ),
        "InvalidOrigin",
    );
    rejects(&MULTI.replace("proof_cap(result)==proof_cap(old(right)) && proof_prefix(result)==proof_prefix(old(right))", "proof_cap(result)==0"), "complete prefix equality");
    rejects(
        &MULTI.replace(
            "proof_prefix(result)==proof_prefix(old(right))",
            "proof_prefix(result)==proof_prefix(right)",
        ),
        "old(owner_parameter)",
    );
    rejects(
        &MULTI.replace(
            "proof_prefix(result)==proof_prefix(old(right))",
            "proof_prefix(result)==proof_append(proof_prefix(old(right)),right)",
        ),
        "immutable copy of exact",
    );
    rejects(
        &MULTI.replace(
            "proof_prefix(result)==proof_prefix(old(right))",
            "proof_prefix(result)==proof_append(proof_append(proof_prefix(old(right)),1),2)",
        ),
        "expected owner contract proof_prefix",
    );
    rejects(
        &MULTI.replace(
            "proof_cap(result)==proof_cap(old(right))",
            "proof_cap(result)==65",
        ),
        "capacity outside",
    );
    rejects(
        &MULTI
            .replace(
                "proof_cap(result)==proof_cap(old(right))",
                "proof_cap(result)==0",
            )
            .replace(
                "proof_prefix(result)==proof_prefix(old(right))",
                "proof_prefix(result)==[1]",
            ),
        "literal initialized prefix exceeds",
    );
}

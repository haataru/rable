use rable_mir::{
    Ty,
    canonical_program::{BodyKind, CallKind, sequence::lower_typed_source},
    owned_sequence as seq,
};

const RECORD: &str = r#"
struct Sample<T,const N:u64>{tick:u64,reading:T,tags:[u8;N]}
#[verified] #[total] fn allow(n:u64)->bool ensures{result==true||result==false}
{if n==0{return true;}else{return false;}}
#[verified] fn append(input:Vec<Sample<i16,const 2>>,item:Sample<i16,const 2>)->Vec<Sample<i16,const 2>> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{(proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_prefix(old(input))) ||
(proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_append(proof_prefix(old(input)),item))}
{
 let mut buffer:Vec<Sample<i16,const 2>>=input;
 let n:u64=vec_len(&buffer);
 let selected:bool=allow(n);
 if selected {let added:bool=vec_try_push(&mut buffer,item);} else {}
 return buffer;
}
#[verified] fn main()->u64 effects [Alloc] ensures{result==0||result==73}
{
 let peer:Vec<u8>=vec_empty::<u8>();
 let mut source:Vec<Sample<i16,const 2>>=vec_empty::<Sample<i16,const 2>>();
 let ok:bool=vec_try_reserve(&mut source,1);
 if ok {} else {vec_drop(source);vec_drop(peer);return 0;}
 let item:Sample<i16,const 2>=new Sample<i16,const 2>{tick:7,reading:-3,tags:[1,255]};
 let returned:Vec<Sample<i16,const 2>>=append(source,item);
 let n:u64=vec_len(&returned);
 let code:u64=score(n);
 vec_drop(returned);vec_drop(peer);return code;
}
#[verified] #[total] fn score(n:u64)->u64 ensures{result==0||result==73}
{if n==1{return n*73;}else{return 0;}}
"#;

#[test]
fn canonical_typed_record_owner_transfer_and_ordinary_calls_keep_global_identity() {
    let p = lower_typed_source(RECORD).unwrap();
    assert_eq!(p.source(), RECORD);
    assert_eq!(p.entry_id(), 2);
    assert_eq!(p.pure_program().functions.len(), 2);
    assert_eq!(
        p.functions()
            .iter()
            .map(|f| (f.id(), f.name(), f.body()))
            .collect::<Vec<_>>(),
        [
            (0, "allow", BodyKind::Pure { mir_index: 0 }),
            (1, "append", BodyKind::Resource),
            (2, "main", BodyKind::Resource),
            (3, "score", BodyKind::Pure { mir_index: 1 })
        ]
    );
    let bodies = p.sequence_bodies();
    assert!(bodies.body(0).is_none() && bodies.body(3).is_none());
    let signature = bodies.pure_signature(0).unwrap();
    assert_eq!(bodies.shapes()[signature.params()[0]], Ty::U64);
    assert_eq!(bodies.shapes()[signature.result()], Ty::Bool);
    let append = p.sequence_function(1).unwrap();
    let seq::FunctionResult::Owner(owner) = append.result else {
        panic!("missing owner return")
    };
    assert!(matches!(bodies.shapes()[owner.shape], Ty::Record { .. }));
    assert!(
        matches!(&append.returns,seq::ReturnRelation::Owner(r) if r.origin==seq::OwnerOrigin::TransferParam(append.params[0]))
    );
    assert_eq!(
        p.calls()
            .iter()
            .map(|site| (site.caller, site.callee, site.kind))
            .collect::<Vec<_>>(),
        [
            (1, 0, CallKind::ResourceToPure),
            (2, 1, CallKind::ResourceToResource),
            (2, 3, CallKind::ResourceToPure)
        ]
    );
    for site in p.calls() {
        let caller = p.sequence_function(site.caller).unwrap();
        let op = &caller.blocks[site.block].ops[site.operation];
        assert!(matches!(op,seq::Op::Call{callee,..} if *callee==site.callee));
        if site.kind == CallKind::ResourceToPure {
            assert!(
                matches!(op,seq::Op::Call{args,dest:seq::CallDest::Copy(_),..} if matches!(args.as_slice(),[seq::CallArg::Copy(seq::Operand::Local(_))]))
            );
        } else {
            assert!(
                matches!(op,seq::Op::Call{args,dest:seq::CallDest::Owner(_),..} if matches!(args.as_slice(),[seq::CallArg::Take(_),seq::CallArg::Copy(_)]))
            );
        }
    }
    assert!(p.sequence_bounds().functions[0].is_none());
    assert!(p.sequence_bounds().functions[3].is_none());
    assert!(p.sequence_bounds().functions[1].is_some());
    assert_eq!(p.sequence_bounds().peak_owners, 2);
    p.check_reconstruction().unwrap();
    let parsed = rable_syntax::parse(RECORD).unwrap();
    assert!(seq::lower_module(&parsed).is_err());
    assert!(rable_mir::canonical_program::lower_source(RECORD).is_err());
}

const TEXT: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] #[total] fn status(n:u64)->u8 ensures{result==42||result==99}
{if n==2{return 42;}else{return 99;}}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==42||result==99}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,2);
 if ready {} else {vec_drop(peer);vec_drop(bytes);return 20;}
 let first:bool=vec_try_push(&mut bytes,195);
 if first {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 let second:bool=vec_try_push(&mut bytes,169);
 if second {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 match string_try_from_utf8(bytes) {
  Result::<String, Vec<u8>>::Ok(text)=>{
   let returned:String=keep(text);
   let n:u64=string_byte_len(&returned);
   let code:u8=status(n);
   let restored:Vec<u8>=string_into_bytes(returned);
   vec_drop(restored);vec_drop(peer);return code;
  },
  Result::<String, Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 99;},
 }
}
"#;
#[test]
fn canonical_typed_text_conversion_retains_exclusive_ownership_and_copy_boundary() {
    let p = lower_typed_source(TEXT).unwrap();
    let keep = p.sequence_function(0).unwrap();
    let seq::FunctionResult::Owner(ty) = keep.result else {
        panic!()
    };
    assert_eq!(ty.flavor, seq::OwnerFlavor::Utf8Text);
    let main = p.sequence_function(2).unwrap();
    assert!(
        main.blocks
            .iter()
            .any(|b| matches!(&b.exit, seq::Exit::TryFromUtf8 { .. }))
    );
    assert!(
        main.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op, seq::Op::IntoBytes { .. }))
    );
    let site = p
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::ResourceToPure)
        .unwrap();
    assert_eq!((site.caller, site.callee), (2, 1));
    assert!(
        matches!(&main.blocks[site.block].ops[site.operation],seq::Op::Call{args,dest:seq::CallDest::Copy(_),..} if matches!(args.as_slice(),[seq::CallArg::Copy(_)]))
    );
    p.check_reconstruction().unwrap();
}

#[test]
fn canonical_typed_rejects_mismatched_owner_shape_call_domain_missing_drop_and_disconnected_pure() {
    let negatives = [
        RECORD.replace("allow(n)", "allow(buffer)"),
        RECORD.replace("fn allow(n:u64)", "fn allow(n:u8)"),
        RECORD.replace("#[verified] #[total] fn allow", "#[verified] fn allow"),
        RECORD.replace("append(source,item)", "append(peer,item)"),
        RECORD.replace(
            "vec_drop(returned);vec_drop(peer);return code;",
            "vec_drop(returned);return code;",
        ),
        RECORD.replace("allow(n)", "true").replace("score(n)", "73"),
        RECORD.replace("return n*73;", "return append(n,n);"),
        TEXT.replace("status(n)", "status(returned)"),
        TEXT.replace("string_into_bytes(returned)", "string_into_bytes(text)"),
    ];
    for negative in negatives {
        assert!(
            lower_typed_source(&negative).is_err(),
            "unexpected structural admission: {negative}"
        );
    }
}

#[test]
fn canonical_typed_reconstruction_is_not_proof_of_pure_contract() {
    // A structurally well-typed but false ordinary claim must not be presented
    // as proved until the separate logic root proves the actual ordinary MIR.
    let wrong = RECORD.replace(
        "ensures{result==0||result==73}
{if n==1",
        "ensures{result==5}
{if n==1",
    );
    assert_ne!(wrong, RECORD);
    let p = lower_typed_source(&wrong).unwrap();
    p.check_reconstruction().unwrap();
    assert_eq!(p.source(), wrong);
}

const LOANS: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn inspect(v:&Vec<Reading>, other:&mut Vec<Limit>)->u8 effects [Alloc] ensures{result==42||result==99}
{
 let n:u64=vec_len(v);
 let code:u8=status(n);
 let ready:bool=vec_try_reserve(other,1);
 return code;
}
#[verified] #[total] fn status(n:u64)->u8 ensures{result==42||result==99}
{if n==0{return 42;}else{return 99;}}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42||result==99}
{
 let readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let answer:u8=inspect(&readings,&mut limits);
 vec_drop(readings);vec_drop(limits);
 return answer;
}
"#;
#[test]
fn canonical_typed_shared_and_exclusive_distinct_nominal_owner_roles_survive_ordinary_call() {
    let p = lower_typed_source(LOANS).unwrap();
    let inspect = p.sequence_function(0).unwrap();
    let seq::LocalKind::Shared(a) = inspect.locals[inspect.params[0]].kind else {
        panic!()
    };
    let seq::LocalKind::Exclusive(b) = inspect.locals[inspect.params[1]].kind else {
        panic!()
    };
    assert_ne!(a, b);
    let main = p.sequence_function(2).unwrap();
    let site = p
        .calls()
        .iter()
        .find(|c| c.kind == CallKind::ResourceToResource)
        .unwrap();
    assert_eq!((site.caller, site.callee), (2, 0));
    assert!(
        matches!(&main.blocks[site.block].ops[site.operation],seq::Op::Call{args,dest:seq::CallDest::Copy(_),..} if matches!(args.as_slice(),[seq::CallArg::Share(a),seq::CallArg::Mut(b)] if a!=b))
    );
    assert!(
        p.calls()
            .iter()
            .any(|c| c.caller == 0 && c.callee == 1 && c.kind == CallKind::ResourceToPure)
    );
    p.check_reconstruction().unwrap();
    for negative in [
        LOANS.replace(
            "inspect(&readings,&mut limits)",
            "inspect(&limits,&mut limits)",
        ),
        LOANS.replace(
            "inspect(&readings,&mut limits)",
            "inspect(&readings,&mut readings)",
        ),
        LOANS.replace("status(n)", "status(v)"),
    ] {
        assert!(lower_typed_source(&negative).is_err());
    }
}

use rable_mir::Ty;
use rable_mir::owned_sequence::*;

const SOURCE: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==99}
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
   let moved:String=text;
   let returned:String=keep(moved);
   let n:u64=string_byte_len(&returned);
   let b:u8=string_byte_at(&returned,0);
   let restored:Vec<u8>=string_into_bytes(returned);
   vec_drop(restored);vec_drop(peer);return 42;
  },
  Result::<String, Vec<u8>>::Err(raw)=>{
   let n:u64=vec_len(&raw);
   vec_drop(raw);vec_drop(peer);return 99;
  },
 }
}
"#;

fn lower(text: &str) -> SequenceModule {
    lower_module(&rable_syntax::parse(text).expect("source parses")).expect("module checks")
}
fn rejects(old: &str, new: &str) {
    assert!(SOURCE.contains(old), "fixture mutation must be effective");
    let source = SOURCE.replace(old, new);
    assert!(
        rable_syntax::parse(&source)
            .and_then(|ast| lower_module(&ast))
            .is_err(),
        "unexpected text admission: {source}"
    );
}

#[test]
fn exact_text_shape_and_exclusive_conversion_edges() {
    let m = lower(SOURCE);
    let byte = m.shapes.iter().position(|t| t == &Ty::U8).unwrap();
    let raw = LocalKind::Owner(OwnerType::vector(byte));
    let text = LocalKind::Owner(OwnerType::text(byte));
    assert_ne!(raw, text);
    assert_eq!(raw.shape(), text.shape());
    assert_eq!(text.loan(), None);
    assert_eq!(
        m.functions[0].result,
        FunctionResult::Owner(OwnerType::text(byte))
    );
    assert_eq!(m.functions[0].locals[0].kind, text);
    let main = &m.functions[m.entry];
    let (source, ok, err, ok_block, err_block) = main
        .blocks
        .iter()
        .find_map(|block| {
            if let Exit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } = block.exit
            {
                Some((source, ok_dest, err_dest, ok_block, err_block))
            } else {
                None
            }
        })
        .expect("actual conversion exit");
    assert_eq!(main.locals[source].kind, raw);
    assert_eq!(main.locals[ok].kind, text);
    assert_eq!(main.locals[err].kind, raw);
    assert_ne!(ok_block, err_block);
    assert!(matches!(main.blocks[ok_block].ops[0], Op::Move { source, .. } if source==ok));
    assert!(
        main.blocks[ok_block]
            .ops
            .iter()
            .any(|op| matches!(op, Op::TextLen { .. }))
    );
    assert!(
        main.blocks[ok_block]
            .ops
            .iter()
            .any(|op| matches!(op, Op::TextAt { .. }))
    );
    assert!(main.blocks[ok_block].ops.iter().any(|op| matches!(op, Op::IntoBytes{source,dest} if main.locals[*source].kind == text && main.locals[*dest].kind == raw)));
    assert!(matches!(main.blocks[err_block].ops[0],Op::Len{owner,..} if owner==err));
    assert_eq!(check_module(&m).unwrap().peak_owners, 2);
    assert_eq!(
        check_copy_module(&m).unwrap_err().issue,
        Issue::UnsupportedText
    );
    assert!(lower_source(&rable_syntax::parse(SOURCE).unwrap()).is_err());
}

#[test]
fn source_rejects_flavor_confusion_loan_escape_and_arbitrary_owning_result() {
    for (old, new) in [
        ("let moved:String=text;", "let moved:Vec<u8>=text;"),
        ("keep(moved)", "keep(&moved)"),
        ("string_byte_len(&returned)", "vec_len(&returned)"),
        ("string_byte_at(&returned,0)", "vec_at(&returned,0)"),
        (
            "let n:u64=string_byte_len(&returned);",
            "let n:bool=vec_try_push(&mut returned,0);",
        ),
        ("string_into_bytes(returned)", "returned"),
        ("vec_drop(restored)", "string_drop(restored)"),
        ("vec_len(&raw)", "string_byte_len(&raw)"),
        ("vec_drop(raw)", "vec_drop(bytes)"),
        (
            "Result::<String, Vec<u8>>::Err(raw)",
            "Result::<String, Vec<u8>>::Ok(raw)",
        ),
        (
            "Result::<String, Vec<u8>>::Ok(text)",
            "Result::<String, Vec<i8>>::Ok(text)",
        ),
        (
            "match string_try_from_utf8(bytes)",
            "match string_try_from_utf8(&bytes)",
        ),
        (
            "match string_try_from_utf8(bytes)",
            "let result:Result<String, Vec<u8>>=string_try_from_utf8(bytes); match result",
        ),
        (
            "fn keep(text:String)->String",
            "fn keep(text:&String)->String",
        ),
        (
            "fn keep(text:String)->String",
            "fn keep(text:&mut String)->String",
        ),
        (
            "fn keep(text:String)->String",
            "fn keep(text:String)->Vec<u8>",
        ),
        (
            "vec_drop(raw);vec_drop(peer);return 99;",
            "vec_drop(peer);return 99;",
        ),
        (
            "let restored:Vec<u8>=string_into_bytes(returned);",
            "let restored:Vec<u8>=string_into_bytes(returned);string_drop(returned);",
        ),
    ] {
        rejects(old, new);
    }
}

#[test]
fn malformed_raw_graph_rejects_even_dead_text_operations_and_payload_roles() {
    let original = lower(SOURCE);
    let byte = original.shapes.iter().position(|t| t == &Ty::U8).unwrap();
    let peer = original.shapes.iter().position(|t| t == &Ty::U16).unwrap();
    let entry = original.entry;
    let block = original.functions[entry]
        .blocks
        .iter()
        .position(|b| matches!(b.exit, Exit::TryFromUtf8 { .. }))
        .unwrap();
    let Exit::TryFromUtf8 {
        source,
        ok_dest,
        err_dest,
        ok_block,
        err_block,
    } = original.functions[entry].blocks[block].exit
    else {
        unreachable!()
    };
    for mutation in 0..6 {
        let mut m = original.clone();
        let f = &mut m.functions[entry];
        match mutation {
            0 => f.locals[ok_dest].kind = LocalKind::Owner(OwnerType::vector(byte)),
            1 => f.locals[err_dest].kind = LocalKind::Owner(OwnerType::text(byte)),
            2 => f.locals[ok_dest].kind = LocalKind::Owner(OwnerType::text(peer)),
            3 => {
                f.blocks[block].exit = Exit::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest: source,
                    ok_block,
                    err_block,
                }
            }
            4 => {
                f.blocks[block].exit = Exit::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ok_block,
                    err_block: ok_block,
                }
            }
            _ => f.locals[err_dest].mutable = true,
        }
        assert!(
            check_module(&m).is_err(),
            "invalid conversion roles {mutation}"
        );
    }
    let mut m = original.clone();
    let f = &mut m.functions[entry];
    let scalar = f
        .locals
        .iter()
        .position(|l| l.kind == LocalKind::Value(byte))
        .unwrap();
    // The entire stored graph must reject raw Vec access to Text, even
    // when it is on a disconnected (and dynamically impossible) block.
    f.blocks.push(Block {
        ops: vec![Op::At {
            owner: ok_dest,
            index: Operand::Literal {
                shape: original.shapes.iter().position(|t| t == &Ty::U64).unwrap(),
                value: Value::U64(0),
            },
            dest: scalar,
        }],
        exit: Exit::Return(Some(Operand::Literal {
            shape: byte,
            value: Value::U8(42),
        })),
    });
    assert_eq!(check_module(&m).unwrap_err().issue, Issue::UnsupportedText);
}

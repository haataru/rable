use rable_logic::{
    SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent, SequenceModuleProofError,
    SequenceModuleResult, TextConversionKind, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, OwnerFlavor, Value};
const SOURCE: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43}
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
   vec_drop(raw);vec_drop(peer);return 43;
  },
 }
}
"#;
fn lower(s: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(s).unwrap()).unwrap()
}
#[test]
fn actual_text_retag_preserves_identity_capacity_and_initialized_prefix() {
    for (second, valid) in [(169, true), (127, false)] {
        let source = SOURCE.replace(
            "vec_try_push(&mut bytes,169)",
            &format!("vec_try_push(&mut bytes,{second})"),
        );
        let m = lower(&source);
        let proof = verify_sequence_module(&m).unwrap();
        assert_eq!(proof.normal_paths(), 2);
        assert_eq!(proof.bounds().peak_owners, 2);
        for row in proof.observations() {
            let events = &row.events;
            let SequenceModuleEvent::Growth { outcome, .. } = events[0] else {
                panic!("expected actual reservation first")
            };
            let conversions = events
                .iter()
                .filter_map(|e| {
                    if let SequenceModuleEvent::TextConversion {
                        site,
                        source,
                        before,
                        dest,
                        after,
                        kind,
                    } = e
                    {
                        Some((site, *source, before, *dest, after, *kind))
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>();
            if outcome == SequenceGrowthOutcome::Denied {
                assert_eq!(row.return_value, Some(Value::U8(20)));
                assert!(conversions.is_empty());
                continue;
            }
            assert_eq!(
                row.return_value,
                Some(Value::U8(if valid { 42 } else { 43 }))
            );
            let prefix = [Value::U8(195), Value::U8(second)];
            assert_eq!(conversions.len(), if valid { 2 } else { 1 });
            for (i, (site, src, before, dst, after, kind)) in conversions.iter().enumerate() {
                assert_ne!(src, dst);
                assert_eq!(site.function, m.entry);
                assert_eq!(before.identity, 0);
                assert_eq!(before.identity, after.identity);
                assert_eq!(before.shape, after.shape);
                assert_eq!(before.capacity, 2);
                assert_eq!(before.capacity, after.capacity);
                assert_eq!(before.prefix, prefix);
                assert_eq!(after.prefix, prefix);
                let expected = if i == 1 {
                    (
                        TextConversionKind::IntoBytes,
                        OwnerFlavor::Utf8Text,
                        OwnerFlavor::Vector,
                    )
                } else if valid {
                    (
                        TextConversionKind::Utf8Ok,
                        OwnerFlavor::Vector,
                        OwnerFlavor::Utf8Text,
                    )
                } else {
                    (
                        TextConversionKind::Utf8Err,
                        OwnerFlavor::Vector,
                        OwnerFlavor::Vector,
                    )
                };
                assert_eq!((*kind, before.flavor, after.flavor), expected);
                assert_eq!(site.site.op.is_some(), i == 1);
            }
            if valid {
                let captures = events
                    .iter()
                    .filter_map(|event| match event {
                        SequenceModuleEvent::OwnerCall { arguments, .. } => Some(arguments),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(captures.len(), 1);
                let [SequenceModuleArgument::Take(old)] = captures[0].as_slice() else {
                    panic!("exact String actual")
                };
                let returned = events
                    .iter()
                    .find_map(|e| match e {
                        SequenceModuleEvent::Return {
                            return_value: SequenceModuleResult::Owner(s),
                            ..
                        } => Some(s),
                        _ => None,
                    })
                    .unwrap();
                assert_eq!(old, returned);
                assert_eq!(old.flavor, OwnerFlavor::Utf8Text);
                assert_eq!(old.identity, 0);
            } else {
                assert!(
                    !events
                        .iter()
                        .any(|e| matches!(e, SequenceModuleEvent::OwnerCall { .. }))
                );
            }
        }
    }
}
#[test]
fn false_actual_string_prefix_and_wrong_utf8_branch_contract_are_refuted() {
    let source = SOURCE.replace(
        "proof_prefix(result)==proof_prefix(old(text))",
        "proof_prefix(result)==[0,0]",
    );
    assert!(matches!(
        verify_sequence_module(&lower(&source)),
        Err(SequenceModuleProofError::UnexpectedOwnerReturn { .. })
    ));
    let source = SOURCE
        .replace(
            "vec_try_push(&mut bytes,169)",
            "vec_try_push(&mut bytes,127)",
        )
        .replace(
            "result==20 || result==42 || result==43",
            "result==20 || result==42",
        );
    assert!(matches!(
        verify_sequence_module(&lower(&source)),
        Err(SequenceModuleProofError::UnexpectedReturn { .. })
    ));
}

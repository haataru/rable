//! Independent literal source fixtures for UTF-8 owner retagging. No proof
//! rows, allocator operations on the host, or compiler text implementation
//! determine the expected outcomes or exact bytes below.
use rable_mir::owned_sequence::{self as ir, OwnerFlavor as F, Value};
use rable_semantics::{
    owned_sequence_reference::{
        Event, Fault, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleReport,
        ModuleResult, Snapshot, TextConversionKind as C, run_module,
    },
    resource_reference::ReserveResponse as R,
};

fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn run(module: &ir::SequenceModule, responses: &[R]) -> ModuleReport {
    run_module(module, responses, ir::MAX_WORK as u64).unwrap()
}
fn octets(snapshot: &Snapshot) -> Vec<u8> {
    snapshot
        .initialized
        .iter()
        .map(|v| match v {
            Value::U8(n) => *n,
            _ => panic!("text owner had non-octet"),
        })
        .collect()
}
fn fixture(payload: &[u8], capacity: usize, peer_growth: bool) -> String {
    let mut pushes = String::new();
    for (i, b) in payload.iter().enumerate() {
        pushes.push_str(&format!("let pushed{i}:bool=vec_try_push(&mut bytes,{b}); if pushed{i} {{}} else {{vec_drop(peer);vec_drop(bytes);return 77;}}\n"));
    }
    let mut reads = String::new();
    for i in 0..payload.len() {
        reads.push_str(&format!("let octet{i}:u8=string_byte_at(&returned,{i});\n"));
    }
    let peer = if peer_growth {
        "let p:bool=vec_try_reserve(&mut peer,1);if p {let stored:bool=vec_try_push(&mut peer,65535);} else {}"
    } else {
        ""
    };
    format!(
        r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{{proof_same_owner(result,old(text))}}
ensures{{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}}
{{let n:u64=string_byte_len(&text);return text;}}
#[verified] fn keep_raw(raw:Vec<u8>)->Vec<u8> effects [Alloc]
ensures{{proof_same_owner(result,old(raw))}}
ensures{{proof_cap(result)==proof_cap(old(raw)) && proof_prefix(result)==proof_prefix(old(raw))}}
{{return raw;}}
#[verified] fn main()->u8 effects [Alloc] ensures{{result==20 || result==42 || result==99}}
{{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,{capacity});
 if ready {{}} else {{vec_drop(peer);vec_drop(bytes);return 20;}}
 {pushes}
 {peer}
 match string_try_from_utf8(bytes) {{
  Result::<String, Vec<u8>>::Ok(text)=>{{
    let returned:String=keep(text);
    let length:u64=string_byte_len(&returned);
    {reads}
    let restored:Vec<u8>=string_into_bytes(returned);
    let restored_length:u64=vec_len(&restored);
    vec_drop(restored);vec_drop(peer);return 42;
  }},
  Result::<String, Vec<u8>>::Err(raw)=>{{
    let returned:Vec<u8>=keep_raw(raw);
    let length:u64=vec_len(&returned);
    vec_drop(returned);vec_drop(peer);return 99;
  }},
 }}
}}
"#
    )
}
fn conversions(report: &ModuleReport) -> Vec<(C, &Snapshot, &Snapshot)> {
    let mut result = vec![];
    for row in &report.steps {
        let ids = row
            .live
            .iter()
            .map(|s| s.owner.id)
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(ids.len(), row.live.len());
        if let ModuleEvent::Operation(Event::TextConversion {
            source,
            before,
            dest,
            after,
            kind,
        }) = &row.event
        {
            assert_eq!(before.local, *source);
            assert_eq!(after.local, *dest);
            assert_ne!(source, dest);
            assert_eq!(before.id, after.id);
            assert_eq!(before.capacity, after.capacity);
            assert_eq!(before.shape, after.shape);
            assert_eq!(before.initialized, after.initialized);
            let expected = match kind {
                C::IntoBytes => (F::Utf8Text, F::Vector),
                C::Utf8Ok => (F::Vector, F::Utf8Text),
                C::Utf8Err => (F::Vector, F::Vector),
            };
            assert_eq!((before.flavor, after.flavor), expected);
            assert!(!row.live.iter().any(|s| s.activation == row.site.activation
                && s.function == row.site.function
                && s.owner.local == *source));
            assert!(row.live.iter().any(|s| s.activation == row.site.activation
                && s.function == row.site.function
                && s.owner == *after));
            assert_eq!(row.site.op.is_some(), *kind == C::IntoBytes);
            result.push((*kind, before, after));
        }
    }
    result
}
fn check(
    report: &ModuleReport,
    bytes: &[u8],
    capacity: u64,
    valid: bool,
    peer_available: bool,
    consumed: usize,
) {
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(Value::U8(if valid { 42 } else { 99 })))
    );
    assert_eq!(report.reserves_consumed, consumed);
    assert_eq!(report.peak_owners, 2);
    assert!(report.live.is_empty());
    let events = conversions(report);
    assert_eq!(
        events.iter().map(|(k, _, _)| *k).collect::<Vec<_>>(),
        if valid {
            vec![C::Utf8Ok, C::IntoBytes]
        } else {
            vec![C::Utf8Err]
        }
    );
    for (_, before, after) in events {
        assert_eq!(before.id.generation(), 0);
        assert_eq!(after.id.generation(), 0);
        assert_eq!(before.capacity, capacity);
        assert_eq!(octets(before), bytes);
        assert_eq!(octets(after), bytes);
    }
    let calls = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Call { arguments, .. } => Some(arguments),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 1);
    let [ModuleArgument::Take(call)] = calls[0].as_slice() else {
        panic!("expected sole owner argument")
    };
    assert_eq!(call.id.generation(), 0);
    assert_eq!(call.flavor, if valid { F::Utf8Text } else { F::Vector });
    assert_eq!(octets(call), bytes);
    assert_eq!(call.capacity, capacity);
    assert!(report.steps.iter().any(|s|matches!(&s.event,ModuleEvent::Return{value:ModuleResult::Owner(o),relation_holds:true,..} if s.site.activation==1&&o.id==call.id&&o.owner_type()==call.owner_type()&&o.capacity==capacity&&octets(o)==bytes)));
    let actual_bytes = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Operation(Event::TextAt { index, value, .. }) => {
                Some((*index, value.value.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if valid {
        assert_eq!(
            actual_bytes,
            bytes
                .iter()
                .enumerate()
                .map(|(i, b)| (i as u64, Value::U8(*b)))
                .collect::<Vec<_>>()
        );
        let lengths = report
            .steps
            .iter()
            .filter_map(|s| match s.event {
                ModuleEvent::Operation(Event::TextLen { length, .. }) => Some(length),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(lengths, [bytes.len() as u64; 2]);
    } else {
        assert!(actual_bytes.is_empty());
    }
    for row in report.steps.iter().filter(|s| {
        s.site.activation == 1
            || matches!(
                s.event,
                ModuleEvent::Operation(Event::TextConversion { .. })
            )
    }) {
        let peer = row
            .live
            .iter()
            .find(|r| r.owner.id.generation() == 1)
            .unwrap();
        assert_eq!(peer.activation, 0);
        assert_eq!(peer.owner.flavor, F::Vector);
        assert_eq!(peer.owner.capacity, u64::from(peer_available));
        assert_eq!(
            peer.owner.initialized,
            if peer_available {
                vec![Value::U16(u16::MAX)]
            } else {
                vec![]
            }
        );
    }
    let drops = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Operation(Event::Drop { retired }) => Some(retired),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(drops.len(), 2);
    assert_eq!(drops[0].id.generation(), 0);
    assert_eq!(drops[0].flavor, F::Vector);
    assert_eq!(drops[0].capacity, capacity);
    assert_eq!(octets(drops[0]), bytes);
    assert_eq!(drops[1].id.generation(), 1);
}
#[test]
fn strict_utf8_literal_boundaries_preserve_owner_and_peer_all_histories() {
    let cases: &[(&[u8], bool)] = &[
        (b"", true),
        (b"\0\n\x7f", true),
        (&[0xc2, 0x80], true),
        (&[0xdf, 0xbf], true),
        (&[0xe0, 0xa0, 0x80], true),
        (&[0xed, 0x9f, 0xbf], true),
        (&[0xee, 0x80, 0x80], true),
        (&[0xef, 0xbf, 0xbf], true),
        (&[0xf0, 0x90, 0x80, 0x80], true),
        (&[0xf4, 0x8f, 0xbf, 0xbf], true),
        (&[b'a', 0, 0xc3, 0xa9, 0xf0, 0x9f, 0x98, 0x80], true),
        (&[0x80], false),
        (&[0xc0, 0xaf], false),
        (&[0xc1, 0xbf], false),
        (&[0xc2], false),
        (&[0xc2, 0x20], false),
        (&[0xe2, 0x82], false),
        (&[0xe0, 0x9f, 0xbf], false),
        (&[0xed, 0xa0, 0x80], false),
        (&[0xf0, 0x90, 0x80], false),
        (&[0xf0, 0x8f, 0xbf, 0xbf], false),
        (&[0xf4, 0x90, 0x80, 0x80], false),
        (&[0xf5, 0x80, 0x80, 0x80], false),
        (&[0xff], false),
        (&[b'a', 0x80, b'z'], false),
        (&[0xc3, 0xa9, 0x80], false),
    ];
    for &(bytes, valid) in cases {
        let capacity = bytes.len() + 2;
        let module = lower(&fixture(bytes, capacity, true));
        for first in [R::Denied, R::Available] {
            for second in [R::Denied, R::Available] {
                let report = run(&module, &[first, second]);
                if first == R::Denied {
                    assert_eq!(
                        report.completion,
                        ModuleCompletion::Returned(Some(Value::U8(20)))
                    );
                    assert_eq!(report.reserves_consumed, 1);
                    assert!(conversions(&report).is_empty());
                    assert!(report.live.is_empty());
                } else {
                    check(
                        &report,
                        bytes,
                        capacity as u64,
                        valid,
                        second == R::Available,
                        2,
                    );
                }
            }
        }
    }
    // Fresh empty zero-capacity text has no positive growth response;
    // the initialized interval (not the capacity) governs UTF-8 validity.
    let zero = lower(&fixture(b"", 0, false));
    check(&run(&zero, &[]), b"", 0, true, false, 0);
}
#[test]
fn truncated_err_preserves_raw_owner_then_appends_and_retries_ok() {
    const SOURCE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut bytes,3);
 if ready {} else {vec_drop(bytes);return 20;}
 let a:bool=vec_try_push(&mut bytes,226);let b:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String, Vec<u8>>::Ok(text)=>{string_drop(text);return 99;},
  Result::<String, Vec<u8>>::Err(raw)=>{
   let mut repaired:Vec<u8>=raw;let pushed:bool=vec_try_push(&mut repaired,172);
   match string_try_from_utf8(repaired) {
    Result::<String, Vec<u8>>::Ok(text)=>{let restored:Vec<u8>=string_into_bytes(text);vec_drop(restored);return 42;},
    Result::<String, Vec<u8>>::Err(raw_again)=>{vec_drop(raw_again);return 99;},
   }
  },
 }
}
"#;
    let module = lower(SOURCE);
    let report = run(&module, &[R::Available]);
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(Value::U8(42)))
    );
    assert_eq!(report.reserves_consumed, 1);
    assert!(report.live.is_empty());
    let values = conversions(&report);
    assert_eq!(values.len(), 3);
    for (i, (kind, before, after)) in values.iter().enumerate() {
        assert_eq!(*kind, [C::Utf8Err, C::Utf8Ok, C::IntoBytes][i]);
        assert_eq!(before.id.generation(), 0);
        assert_eq!(after.id.generation(), 0);
        assert_eq!(before.capacity, 3);
        assert_eq!(
            octets(before),
            if i == 0 {
                vec![226, 130]
            } else {
                vec![226, 130, 172]
            }
        );
    }
    let denied = run(&module, &[R::Denied]);
    assert_eq!(
        denied.completion,
        ModuleCompletion::Returned(Some(Value::U8(20)))
    );
    assert!(conversions(&denied).is_empty());
}
#[test]
fn text_byte_read_outside_initialized_prefix_and_incomplete_growth_are_distinct() {
    let source = fixture(&[0xc3, 0xa9], 4, false)
        .replace("string_byte_at(&returned,0)", "string_byte_at(&returned,2)");
    let module = lower(&source);
    let missing = run(&module, &[]);
    assert_eq!(
        missing.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    assert_eq!(missing.reserves_consumed, 0);
    assert!(conversions(&missing).is_empty());
    let fault = run(&module, &[R::Available]);
    assert_eq!(
        fault.completion,
        ModuleCompletion::Fault(Fault::IndexOutsidePrefix)
    );
    assert_eq!(fault.reserves_consumed, 1);
    assert_eq!(conversions(&fault).len(), 1);
    assert!(
        !fault
            .steps
            .iter()
            .any(|s| matches!(s.event, ModuleEvent::Operation(Event::TextAt { .. })))
    );
    let text = fault
        .live
        .iter()
        .find(|x| x.owner.flavor == F::Utf8Text)
        .unwrap();
    assert_eq!(octets(&text.owner), [0xc3, 0xa9]);
    assert_eq!(text.owner.capacity, 4);
}
#[test]
fn forged_raw_operation_on_text_and_unselected_payload_role_reject_before_execution() {
    let source = fixture(b"a", 3, false);
    let module = lower(&source);
    let mut wrong = module.clone();
    let entry = wrong.entry;
    let op = wrong.functions[entry]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find(|o| matches!(o, ir::Op::TextLen { .. }))
        .unwrap();
    let ir::Op::TextLen { owner, dest } = *op else {
        unreachable!()
    };
    *op = ir::Op::Len { owner, dest };
    assert!(run_module(&wrong, &[R::Available], ir::MAX_WORK as u64).is_err());
    let mut wrong = module;
    let entry = wrong.entry;
    let err = wrong.functions[entry]
        .blocks
        .iter()
        .find_map(|b| match b.exit {
            ir::Exit::TryFromUtf8 { err_dest, .. } => Some(err_dest),
            _ => None,
        })
        .unwrap();
    let shape = wrong.functions[entry].locals[err].kind.shape();
    wrong.functions[entry].locals[err].kind = ir::LocalKind::Owner(ir::OwnerType::text(shape));
    assert!(run_module(&wrong, &[R::Available], ir::MAX_WORK as u64).is_err());
}

//! Mathematical correspondence only; no source append instruction or native
//! admission. The checked declarations supply exact owner flavors and layout.
use rable_logic::{
    SequenceByteError as E, TextAppendOutcome as O, TypedByteOwnerSnapshot,
    model_composed_text_append, prepare_composed_text_graph, verify_sequence_module,
};
use rable_mir::owned_sequence::{self as ir, OwnerFlavor};
use rable_semantics::{
    resource_reference::ReserveResponse as R,
    text_append_reference::{TextAppendReferenceError as RefError, append_text_reference},
};

const SOURCE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==42} {
 let a:Vec<u8>=vec_empty::<u8>();
 let b:Vec<u8>=vec_empty::<u8>();
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{
   let mut dst:String=t;
   match string_try_from_utf8(b) {
   Result::<String,Vec<u8>>::Ok(src)=>{string_drop(src);string_drop(dst);return 42;},
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);return 42;},
   }
 },
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);return 42;},
 }
}
"#;

fn with_model(
    check: impl FnOnce(
        &rable_logic::PreparedComposedTextGraph<'_>,
        usize,
        TypedByteOwnerSnapshot,
        TypedByteOwnerSnapshot,
    ),
) {
    let m = ir::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let verified = verify_sequence_module(&m).unwrap();
    let graph = prepare_composed_text_graph(&verified).unwrap();
    let f = &m.functions[m.entry];
    let get = |mutable, identity| {
        let (local, decl) = f
            .locals
            .iter()
            .enumerate()
            .rfind(|(_, d)| {
                d.mutable == mutable
                    && d.kind
                        .owner_type()
                        .is_some_and(|o| o.flavor == OwnerFlavor::Utf8Text)
            })
            .unwrap();
        let shape = decl.kind.owner_type().unwrap().shape;
        TypedByteOwnerSnapshot {
            local,
            identity,
            shape,
            flavor: OwnerFlavor::Utf8Text,
            byte_capacity: 0,
            initialized: vec![],
        }
    };
    check(&graph, m.entry, get(true, 0), get(false, 1));
}

#[test]
fn composed_text_append_checks_complete_utf8_prefixes_and_allocation_outcomes() {
    with_model(|graph, function, mut dst, mut src| {
        let inputs = [
            "",
            "\0",
            "abc",
            "\u{7f}",
            "\u{80}",
            "\u{7ff}",
            "\u{800}",
            "\u{d7ff}",
            "\u{e000}",
            "\u{ffff}",
            "\u{10000}",
            "\u{10ffff}",
            "a\u{20ac}\u{1f642}",
        ];
        let limit = graph.layout(dst.shape).unwrap().byte_capacity();
        assert_eq!(limit, 64);
        for a in inputs {
            for b in inputs {
                for cap in [a.len() as u64, limit] {
                    dst.initialized = a.as_bytes().to_vec();
                    dst.byte_capacity = cap;
                    src.initialized = b.as_bytes().to_vec();
                    src.byte_capacity = b.len() as u64;
                    for response in [None, Some(R::Denied), Some(R::Available)] {
                        let got = model_composed_text_append(graph, function, &dst, &src, response);
                        let expected = append_text_reference(
                            &dst.initialized,
                            cap,
                            &src.initialized,
                            src.byte_capacity,
                            limit,
                            response,
                        );
                        match expected {
                            Err(RefError::MissingResponse) => {
                                assert_eq!(got, Err(E::MissingResponse))
                            }
                            Ok(reference) => {
                                let got = got.unwrap();
                                assert_eq!(got.destination.initialized, reference.bytes);
                                assert_eq!(got.destination.byte_capacity, reference.capacity);
                                assert_eq!(got.response_consumed, reference.consumed);
                                assert_eq!(got.outcome == O::Appended, reference.accepted);
                                assert_eq!(got.source, src);
                                assert_eq!(got.destination.identity, dst.identity);
                                assert_eq!(got.destination.local, dst.local);
                                assert_eq!(got.destination.owner_type(), dst.owner_type());
                                if reference.accepted {
                                    assert!(
                                        got.destination.initialized.starts_with(&dst.initialized)
                                    );
                                } else {
                                    assert_eq!(got.destination, dst);
                                }
                            }
                            other => panic!("invalid reference setup {other:?}"),
                        }
                    }
                }
            }
        }
        dst.initialized = vec![b'a'; 64];
        dst.byte_capacity = 64;
        src.initialized = vec![b'b'];
        src.byte_capacity = 1;
        for response in [None, Some(R::Denied), Some(R::Available)] {
            let got = model_composed_text_append(graph, function, &dst, &src, response).unwrap();
            assert_eq!(got.outcome, O::CapacityExceeded);
            assert!(!got.response_consumed);
            assert_eq!((got.destination, got.source), (dst.clone(), src.clone()));
        }
    });
}

#[test]
fn composed_text_append_rejects_malformed_and_aliased_owners_before_growth() {
    with_model(|graph, function, dst, mut src| {
        for bad in [
            &[0xc0, 0x80][..],
            &[0xed, 0xa0, 0x80],
            &[0xf4, 0x90, 0x80, 0x80],
            &[0xe2, 0x82],
            &[0x80],
        ] {
            src.initialized = bad.to_vec();
            src.byte_capacity = bad.len() as u64;
            assert_eq!(
                model_composed_text_append(graph, function, &dst, &src, Some(R::Available)),
                Err(E::Invariant)
            );
            assert_eq!(
                append_text_reference(
                    &dst.initialized,
                    dst.byte_capacity,
                    &src.initialized,
                    src.byte_capacity,
                    64,
                    Some(R::Available)
                ),
                Err(RefError::InvalidPrefix)
            );
        }
        src.initialized.clear();
        src.byte_capacity = 0;
        src.identity = dst.identity;
        assert_eq!(
            model_composed_text_append(graph, function, &dst, &src, None),
            Err(E::WrongRole)
        );
        assert_eq!(
            model_composed_text_append(graph, function, &dst, &dst, None),
            Err(E::WrongRole)
        );
        src.identity = 1;
        src.flavor = OwnerFlavor::Vector;
        assert_eq!(
            model_composed_text_append(graph, function, &dst, &src, None),
            Err(E::WrongRole)
        );
    });
}

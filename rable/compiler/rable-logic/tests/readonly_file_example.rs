//! Source-level acceptance evidence for the example, without native I/O.
use rable_logic::{
    ByteBufferError, ProofFileOpenOutcome as Open, ProofFileReadOutcome as Read, ProofValue,
    VerifiedFileBuffer, verify_byte_buffer_file,
};
use rable_mir::byte_buffer::{Operand, lower_source_file};
use rable_semantics::byte_buffer_cfg::explore_closed_file;

const SOURCE: &str = include_str!("../../../examples/readonly-file/main.rb");

fn checked(source: &str) -> VerifiedFileBuffer {
    let (function, allowed) = lower_source_file(&rable_syntax::parse(source).unwrap()).unwrap();
    let proof = verify_byte_buffer_file(&function, &allowed).unwrap();
    let reference = explore_closed_file(&function, 65_536).unwrap();
    proof.check_reference_observations(&reference).unwrap();
    proof
}

fn marker(byte: u8) -> u8 {
    match byte {
        b'A' => 0,
        0 => 8,
        _ => 9,
    }
}

#[test]
fn actual_example_correlates_every_byte_with_read_prefix_and_close() {
    // The large-reserve companion also has exactly one positive read;
    // capacity does not change the transfer count or initialized prefix.
    for source in [
        SOURCE.to_owned(),
        SOURCE.replace(
            "vec_try_reserve(&mut bytes, 1)",
            "vec_try_reserve(&mut bytes, 1048576)",
        ),
    ] {
        let proof = checked(&source);
        assert_eq!(proof.normal_paths(), 520);
        let observations = proof.observed_normal_observations();
        assert_eq!(observations.len(), 520);
        let before_open = observations
            .iter()
            .filter(|o| o.open.is_none())
            .collect::<Vec<_>>();
        assert_eq!(before_open.len(), 1);
        assert!(before_open.iter().all(|o| {
            o.read.is_none() && o.close.is_none() && o.return_value == ProofValue::U8(5)
        }));
        let denied_open = observations
            .iter()
            .filter(|o| {
                o.open
                    .as_ref()
                    .is_some_and(|open| open.outcome == Open::Error(1))
            })
            .collect::<Vec<_>>();
        assert_eq!(denied_open.len(), 1);
        assert!(denied_open.iter().all(|o| {
            o.open.as_ref().unwrap().path == b"a"
                && o.read.is_none()
                && o.close.is_none()
                && o.return_value == ProofValue::U8(3)
        }));
        let mut no_read_closes = 0;
        for o in observations {
            let Some(open) = &o.open else { continue };
            if open.outcome != Open::Opened {
                assert_eq!(open.outcome, Open::Error(1));
                continue;
            }
            assert_eq!(open.path, b"a");
            let close = o.close.expect("successful open must be consumed");
            let primary = if let Some(read) = &o.read {
                assert_eq!(read.requested, 1);
                match read.outcome {
                    Read::Data(byte) => {
                        assert_eq!(read.prefix_after, [byte]);
                        marker(byte)
                    }
                    Read::Eof => {
                        assert!(read.prefix_after.is_empty());
                        1
                    }
                    Read::Error => {
                        assert!(read.prefix_after.is_empty());
                        2
                    }
                }
            } else {
                no_read_closes += 1;
                // Destination reserve was denied after the open.
                5
            };
            assert_eq!(
                o.return_value,
                ProofValue::U8(if close { primary } else { 7 })
            );
        }
        assert_eq!(no_read_closes, 2);
        for outcome in (0..=u8::MAX)
            .map(Read::Data)
            .chain([Read::Eof, Read::Error])
        {
            for close in [true, false] {
                assert_eq!(
                    observations
                        .iter()
                        .filter(|o| {
                            o.read.as_ref().is_some_and(|read| read.outcome == outcome)
                                && o.close == Some(close)
                        })
                        .count(),
                    1,
                    "{outcome:?}, close={close}"
                );
            }
        }
    }
}

#[test]
fn application_path_policy_does_not_invent_an_open_or_close() {
    for octet in [0, 255] {
        let source = SOURCE.replace(
            "vec_try_push(&mut path, 97)",
            &format!("vec_try_push(&mut path, {octet})"),
        );
        let proof = checked(&source);
        assert_eq!(proof.normal_paths(), 2);
        let observations = proof.observed_normal_observations();
        assert_eq!(observations.len(), 2);
        assert!(
            observations
                .iter()
                .all(|o| { o.open.is_none() && o.read.is_none() && o.close.is_none() })
        );
        for value in [5, 6] {
            assert!(
                observations
                    .iter()
                    .any(|o| o.return_value == ProofValue::U8(value))
            );
        }
    }
    let empty = SOURCE
        .replace(
            "vec_try_reserve(&mut path, 1)",
            "vec_try_reserve(&mut path, 0)",
        )
        .replace(
            "let pushed: bool = vec_try_push(&mut path, 97);",
            "let pushed: bool = true;",
        );
    let proof = checked(&empty);
    assert_eq!(proof.normal_paths(), 1);
    let observations = proof.observed_normal_observations();
    assert_eq!(observations.len(), 1);
    assert_eq!(observations[0].return_value, ProofValue::U8(6));
    assert!(
        observations[0].open.is_none()
            && observations[0].read.is_none()
            && observations[0].close.is_none()
    );

    // Bypassing the application predicate for a raw empty path yields
    // the invalid-path Err variant, not a live resource or ordinary EOF.
    let raw = empty.replace("if invalid { vec_drop(path); return 6; }", "");
    let proof = checked(&raw);
    assert_eq!(proof.normal_paths(), 1);
    let observations = proof.observed_normal_observations();
    assert_eq!(observations.len(), 1);
    let raw = &observations[0];
    assert!(
        raw.open
            .as_ref()
            .is_some_and(|o| { o.path.is_empty() && o.outcome == Open::Error(3) })
    );
    assert_eq!(raw.return_value, ProofValue::U8(3));
    assert!(raw.read.is_none() && raw.close.is_none());
}

#[test]
fn actual_example_invalid_index_and_false_marker_contract_refute() {
    let wrong = SOURCE.replace("vec_at(&bytes, 0)", "vec_at(&bytes, 1)");
    let (function, allowed) = lower_source_file(&rable_syntax::parse(&wrong).unwrap()).unwrap();
    assert!(matches!(
        verify_byte_buffer_file(&function, &allowed),
        Err(ByteBufferError::OutOfBounds {
            index: 1,
            initialized: 1,
            ..
        })
    ));
    let false_contract = SOURCE.replace(
        "result == 7 || result == 8 || result == 9",
        "result == 7 || result == 8",
    );
    let (function, allowed) =
        lower_source_file(&rable_syntax::parse(&false_contract).unwrap()).unwrap();
    assert!(matches!(
        verify_byte_buffer_file(&function, &allowed),
        Err(ByteBufferError::UnexpectedReturn {
            actual: Some(Operand::U8(9)),
            ..
        })
    ));
}

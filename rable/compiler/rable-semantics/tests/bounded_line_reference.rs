use rable_semantics::bounded_line_reference::{
    CAPACITY, Incomplete, LineKind, LineObservation, MAX_READS, ParserTransport, ReadOutcome,
    observe,
};

/// Independent specification: locate the stopping response in the finite
/// window first, then calculate its prefix and weighted base-256 digits.
/// Unlike the implementation, it never builds a mutable prefix or uses
/// little-endian conversion to produce the result words.
fn expected(replies: &[ReadOutcome]) -> Result<LineObservation<'_>, Incomplete> {
    let stop = replies
        .iter()
        .take(17)
        .enumerate()
        .position(|(i, r)| i == 16 || !matches!(r, ReadOutcome::Byte(byte) if *byte != b'\n'));
    let prefix = &replies[..stop.unwrap_or(replies.len())];
    let stored = std::array::from_fn(|i| match prefix.get(i) {
        Some(ReadOutcome::Byte(b)) => *b,
        Some(_) => panic!("a terminal was missed"),
        None => 0,
    });
    let word = |offset: usize| {
        (0..8)
            .rev()
            .fold(0u64, |sum, i| sum * 256 + u64::from(stored[i + offset]))
    };
    let used = prefix.len() as u8;
    let lo = word(0);
    let hi = word(8);
    let Some(i) = stop else {
        return Err(Incomplete {
            stored,
            used,
            lo,
            hi,
            attempts: used,
            consumed: used,
        });
    };
    let terminal = replies[i];
    let kind = match terminal {
        ReadOutcome::Byte(b'\n') => LineKind::Lf,
        ReadOutcome::Byte(_) => LineKind::Overflow,
        ReadOutcome::Eof if prefix.is_empty() => LineKind::EmptyEof,
        ReadOutcome::Eof => LineKind::PartialEof,
        ReadOutcome::Error => LineKind::ReadError,
    };
    Ok(LineObservation {
        kind,
        stored,
        used,
        lo,
        hi,
        attempts: used + 1,
        consumed: used + u8::from(matches!(terminal, ReadOutcome::Byte(_))),
        unused: &replies[i + 1..],
    })
}

fn check(replies: &[ReadOutcome]) {
    let actual = observe(replies);
    let expected = expected(replies);
    assert_eq!(actual, expected, "{replies:?}");
    match actual {
        Ok(obs) => {
            // All active cells correspond to data before the terminal, all
            // inactive cells are zero. Packing does not erase the observed
            // prefix on overflow, EOF or error (Lean decode_line_exact,
            // read_terminal_keeps_prefix, seventeenth_non_lf).
            let mut decoded = obs.lo.to_le_bytes().to_vec();
            decoded.extend(obs.hi.to_le_bytes());
            assert_eq!(decoded, obs.stored);
            assert!(obs.stored[usize::from(obs.used)..].iter().all(|&b| b == 0));
            assert!(
                obs.stored[..usize::from(obs.used)]
                    .iter()
                    .all(|&b| b != b'\n')
            );
            assert!(usize::from(obs.used) <= CAPACITY);
            assert!(usize::from(obs.attempts) <= MAX_READS);
            assert_eq!(obs.attempts, obs.used + 1);
            assert_eq!(
                obs.consumed,
                obs.used + u8::from(matches!(obs.kind, LineKind::Lf | LineKind::Overflow))
            );
            assert_eq!(obs.unused, &replies[usize::from(obs.attempts)..]);
            // Same result when all unread replies are omitted, proving the
            // observation is independent of the suffix in these test cases.
            let truncated = observe(&replies[..usize::from(obs.attempts)]).unwrap();
            assert_eq!(truncated, LineObservation { unused: &[], ..obs });
            let expected_transport = match obs.kind {
                LineKind::Lf | LineKind::PartialEof => Some(ParserTransport {
                    lo: obs.lo,
                    hi: obs.hi,
                    used: u64::from(obs.used),
                }),
                LineKind::Overflow => {
                    assert_eq!((obs.used, obs.attempts, obs.consumed), (16, 17, 17));
                    Some(ParserTransport {
                        lo: obs.lo,
                        hi: obs.hi,
                        used: 17,
                    })
                }
                LineKind::EmptyEof | LineKind::ReadError => None,
            };
            assert_eq!(obs.parser_transport(), expected_transport);
        }
        Err(incomplete) => {
            assert_eq!(usize::from(incomplete.used), replies.len());
            assert_eq!(incomplete.attempts, incomplete.used);
            assert_eq!(incomplete.consumed, incomplete.used);
            assert!(replies.len() <= CAPACITY);
            assert!(
                replies
                    .iter()
                    .all(|reply| matches!(reply, ReadOutcome::Byte(b) if *b != b'\n'))
            );
            assert!(incomplete.stored[replies.len()..].iter().all(|&b| b == 0));
        }
    }
}

fn bytes(data: &[u8]) -> Vec<ReadOutcome> {
    data.iter().copied().map(ReadOutcome::Byte).collect()
}

#[test]
fn literal_vectors_match_the_independent_python_line_oracle() {
    // Shared known vectors from the independent existing Python oracle.
    use ReadOutcome::{Byte, Eof, Error};
    let mut replies = bytes(b"91 92");
    replies.extend([Eof, Byte(b'x')]);
    let obs = observe(&replies).unwrap();
    assert_eq!(
        (
            obs.kind,
            obs.lo,
            obs.hi,
            obs.used,
            obs.attempts,
            obs.consumed
        ),
        (LineKind::PartialEof, 0x3239203139, 0, 5, 6, 5)
    );
    assert_eq!(obs.unused, [Byte(b'x')]);
    replies[5] = Error;
    let obs = observe(&replies).unwrap();
    assert_eq!(
        (
            obs.kind,
            obs.lo,
            obs.hi,
            obs.used,
            obs.attempts,
            obs.consumed
        ),
        (LineKind::ReadError, 0x3239203139, 0, 5, 6, 5)
    );
    assert_eq!(obs.parser_transport(), None);

    let mut replies = bytes(b"12345678ABCDEFGH\nTAIL");
    let obs = observe(&replies).unwrap();
    assert_eq!(
        (
            obs.kind,
            obs.lo,
            obs.hi,
            obs.used,
            obs.attempts,
            obs.consumed
        ),
        (
            LineKind::Lf,
            0x3837363534333231,
            0x4847464544434241,
            16,
            17,
            17
        )
    );
    assert_eq!(obs.unused, bytes(b"TAIL"));
    replies[16] = Byte(b'X');
    let obs = observe(&replies).unwrap();
    assert_eq!(
        (
            obs.kind,
            obs.lo,
            obs.hi,
            obs.used,
            obs.attempts,
            obs.consumed
        ),
        (
            LineKind::Overflow,
            0x3837363534333231,
            0x4847464544434241,
            16,
            17,
            17
        )
    );
    assert_eq!(obs.parser_transport().unwrap().used, 17);
    assert_eq!(observe(&[Eof]).unwrap().kind, LineKind::EmptyEof);
    assert_eq!(observe(&[Byte(b'\n')]).unwrap().kind, LineKind::Lf);
    assert_ne!(
        observe(&[Eof]).unwrap().parser_transport(),
        observe(&[Byte(b'\n')]).unwrap().parser_transport()
    );
    assert_eq!(LineKind::Lf.code(), 0);
    assert_eq!(LineKind::PartialEof.code(), 1);
    assert_eq!(LineKind::EmptyEof.code(), 2);
    assert_eq!(LineKind::Overflow.code(), 3);
    assert_eq!(LineKind::ReadError.code(), 4);
}

#[test]
fn every_octet_after_every_bounded_prefix_and_termination_case() {
    use ReadOutcome::{Byte, Eof, Error};
    let data = b"-22 91\t92 70    ";
    assert_eq!(data.len(), 16);
    for used in 0..=CAPACITY {
        let prefix = bytes(&data[..used]);
        check(&prefix);
        for terminal in [Eof, Error] {
            let mut replies = prefix.clone();
            replies.extend([terminal, Byte(b'\n'), Byte(255), Error]);
            check(&replies);
        }
        for byte in u8::MIN..=u8::MAX {
            let mut replies = prefix.clone();
            replies.extend([Byte(byte), Byte(b'\n'), Eof, Error]);
            check(&replies);
        }
    }
}

#[test]
fn exhaustive_short_schedules_and_seeded_long_suffixes() {
    use ReadOutcome::{Byte, Eof, Error};
    let alphabet = [Byte(0), Byte(b'\n'), Byte(255), Eof, Error];
    for len in 0..=6 {
        for mut word in 0..5usize.pow(len) {
            let replies = (0..len)
                .map(|_| {
                    let r = alphabet[word % 5];
                    word /= 5;
                    r
                })
                .collect::<Vec<_>>();
            check(&replies);
        }
    }
    let mut seed = 0x1b8fa6cc19d35207u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    for _ in 0..2000 {
        let len = (next() % 129) as usize;
        let replies = (0..len)
            .map(|_| match next() % 258 {
                256 => Eof,
                257 => Error,
                byte => Byte(byte as u8),
            })
            .collect::<Vec<_>>();
        check(&replies);
    }
    let huge_suffix = [Byte(255); 4096];
    check(&huge_suffix);
    let empty = observe(&[]).unwrap_err();
    assert_eq!((empty.used, empty.attempts, empty.consumed), (0, 0, 0));
    // Seventeen nonterminal responses are impossible (Lean seventeen_cannot_continue).
    assert!(matches!(observe(&[Byte(255); 17]), Ok(o) if o.kind == LineKind::Overflow));
}

//! UTF-8 scalar grammar for the closed proof checker. This is intentionally
//! not a call to the reference interpreter, runtime, or a host string API.
//! Each successful pattern consumes exactly one complete scalar encoding.

pub(crate) fn valid_utf8(mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        bytes = match bytes {
            [0x00..=0x7f, tail @ ..] => tail,
            [0xc2..=0xdf, 0x80..=0xbf, tail @ ..] => tail,
            // E0 removes overlong three-byte encodings; ED excludes
            // UTF-16 surrogate code points. Every other legal leader
            // accepts any two continuation bytes.
            [0xe0, 0xa0..=0xbf, 0x80..=0xbf, tail @ ..]
            | [0xe1..=0xec, 0x80..=0xbf, 0x80..=0xbf, tail @ ..]
            | [0xed, 0x80..=0x9f, 0x80..=0xbf, tail @ ..]
            | [0xee..=0xef, 0x80..=0xbf, 0x80..=0xbf, tail @ ..] => tail,
            // F0 removes overlong four-byte encodings; F4 bounds the
            // code point by U+10FFFF.
            [0xf0, 0x90..=0xbf, 0x80..=0xbf, 0x80..=0xbf, tail @ ..]
            | [
                0xf1..=0xf3,
                0x80..=0xbf,
                0x80..=0xbf,
                0x80..=0xbf,
                tail @ ..,
            ]
            | [0xf4, 0x80..=0x8f, 0x80..=0xbf, 0x80..=0xbf, tail @ ..] => tail,
            _ => return false,
        };
    }
    true
}

#[cfg(test)]
mod tests {
    use super::valid_utf8;

    #[test]
    fn exact_boundary_sequences_and_truncated_tails() {
        let valid: &[&[u8]] = &[
            &[],
            &[0],
            &[127],
            &[0xc2, 0x80],
            &[0xdf, 0xbf],
            &[0xe0, 0xa0, 0x80],
            &[0xed, 0x9f, 0xbf],
            &[0xee, 0x80, 0x80],
            &[0xef, 0xbf, 0xbf],
            &[0xf0, 0x90, 0x80, 0x80],
            &[0xf4, 0x8f, 0xbf, 0xbf],
        ];
        for v in valid {
            assert!(valid_utf8(v), "{v:x?}");
            if v.len() > 1 {
                for n in 1..v.len() {
                    assert!(!valid_utf8(&v[..n]), "{v:x?} truncated at {n}");
                }
            }
        }
        let invalid: &[&[u8]] = &[
            &[0x80],
            &[0xbf],
            &[0xc0, 0xaf],
            &[0xc1, 0xbf],
            &[0xe0, 0x9f, 0xbf],
            &[0xed, 0xa0, 0x80],
            &[0xed, 0xbf, 0xbf],
            &[0xf0, 0x8f, 0xbf, 0xbf],
            &[0xf4, 0x90, 0x80, 0x80],
            &[0xf5, 0x80, 0x80, 0x80],
            &[0xff],
            &[0xe1, 0x80, 0x00],
            &[0xf1, 0x80, 0x80, 0xc0],
            &[0x61, 0xe2, 0x82],
            &[0xc2, 0x80, 0x80],
        ];
        for v in invalid {
            assert!(!valid_utf8(v), "{v:x?}");
        }
        let mut joined = Vec::new();
        for v in valid {
            joined.extend_from_slice(v);
        }
        assert!(valid_utf8(&joined));
        for v in invalid {
            let mut s = joined.clone();
            s.extend_from_slice(v);
            s.push(0x61);
            assert!(!valid_utf8(&s));
        }
    }

    #[test]
    fn every_single_and_double_byte_input_matches_host_oracle() {
        for a in 0..=u8::MAX {
            assert_eq!(valid_utf8(&[a]), std::str::from_utf8(&[a]).is_ok());
            for b in 0..=u8::MAX {
                let seq = [a, b];
                assert_eq!(
                    valid_utf8(&seq),
                    std::str::from_utf8(&seq).is_ok(),
                    "{seq:x?}"
                );
            }
        }
    }

    #[test]
    fn every_unicode_scalar_has_an_accepted_canonical_encoding() {
        for code in 0..=0x10ffff {
            if let Some(c) = char::from_u32(code) {
                let mut buf = [0u8; 4];
                let s = c.encode_utf8(&mut buf);
                assert!(valid_utf8(s.as_bytes()), "U+{code:04X}");
            }
        }
    }

    #[test]
    fn targeted_three_and_four_byte_grid_matches_host_oracle() {
        // Every combination of the discriminating boundary classes, with
        // representative interior bytes and invalid leaders/continuations.
        let xs = [
            0, 0x7f, 0x80, 0x81, 0x8f, 0x90, 0x9f, 0xa0, 0xbe, 0xbf, 0xc0, 0xc2, 0xdf, 0xe0, 0xe1,
            0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xff,
        ];
        for a in xs {
            for b in xs {
                for c in xs {
                    let short = [a, b, c];
                    assert_eq!(
                        valid_utf8(&short),
                        std::str::from_utf8(&short).is_ok(),
                        "{short:x?}"
                    );
                    for d in xs {
                        let long = [a, b, c, d];
                        assert_eq!(
                            valid_utf8(&long),
                            std::str::from_utf8(&long).is_ok(),
                            "{long:x?}"
                        );
                    }
                }
            }
        }
    }
}

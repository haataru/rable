//! Independent UTF-8 framing oracle for MIR and decoded model tests.
//! Construct valid incomplete prefixes from the standard scalar encoder;
//! use strict decoding only to recognize a complete first scalar.
use std::collections::BTreeMap;

fn prefix_key(bytes: &[u8]) -> (usize, u32) {
    (
        bytes.len(),
        bytes.iter().fold(0, |acc, &b| (acc << 8) | u32::from(b)),
    )
}
pub fn incomplete_prefixes() -> BTreeMap<(usize, u32), u64> {
    // Construct the exact set from the host's Unicode scalar encoder,
    // independently of the Rable lead-byte and continuation predicates.
    let mut valid = BTreeMap::new();
    for cp in 0..=0x10ffff {
        let Some(ch) = char::from_u32(cp) else {
            continue;
        };
        let mut storage = [0; 4];
        let full = ch.encode_utf8(&mut storage).as_bytes();
        for n in 1..full.len() {
            if let Some(previous) = valid.insert(prefix_key(&full[..n]), full.len() as u64) {
                assert_eq!(previous, full.len() as u64);
            }
        }
    }
    valid
}
pub fn oracle(bytes: [u8; 4], used: u64, prefixes: &BTreeMap<(usize, u32), u64>) -> (u64, u8) {
    if used > 4 {
        return (0, 4);
    }
    if used == 0 {
        return (0, 2);
    }
    let active = &bytes[..used as usize];
    for n in 1..=active.len() {
        if std::str::from_utf8(&active[..n]).is_ok_and(|s| s.chars().count() == 1) {
            return (n as u64, 0);
        }
    }
    match prefixes.get(&prefix_key(active)) {
        Some(&width) => (width, 1),
        None => (0, 3),
    }
}

pub const CASES: [([u8; 4], u64); 48] = [
    ([0, 0xff, 0xff, 0xff], 0),
    ([0; 4], u64::MAX),
    ([65; 4], 5),
    ([0, 0xff, 0xff, 0xff], 1),
    ([0x7f, 0x80, 0xff, 0xff], 4),
    ([0x80, 0, 0, 0], 1),
    ([0xc0, 0x80, 0xff, 0xff], 2),
    ([0xc1, 0xbf, 0xff, 0xff], 2),
    ([0xc2, 0xff, 0xff, 0xff], 1),
    ([0xc2, 0x80, 0xff, 0xff], 2),
    ([0xdf, 0xbf, 0xff, 0xff], 2),
    ([0xdf, 0xc0, 0xff, 0xff], 2),
    ([0xe0, 0, 0, 0], 1),
    ([0xe0, 0x9f, 0xff, 0xff], 2),
    ([0xe0, 0xa0, 0xff, 0xff], 2),
    ([0xe0, 0xa0, 0x80, 0xff], 3),
    ([0xe0, 0xa0, 0x7f, 0xff], 3),
    ([0xe1, 0x80, 0xbf, 0xff], 3),
    ([0xec, 0xbf, 0xbf, 0xff], 4),
    ([0xed, 0xa0, 0xff, 0xff], 2),
    ([0xed, 0x9f, 0xff, 0xff], 2),
    ([0xed, 0x9f, 0xbf, 0xff], 3),
    ([0xed, 0x9f, 0xc0, 0xff], 3),
    ([0xef, 0xbf, 0xbf, 0xff], 4),
    ([0xf0, 0xff, 0xff, 0xff], 1),
    ([0xf0, 0x8f, 0xff, 0xff], 2),
    ([0xf0, 0x90, 0xff, 0xff], 2),
    ([0xf0, 0x90, 0x80, 0xff], 3),
    ([0xf0, 0x90, 0x80, 0x80], 4),
    ([0xf0, 0x90, 0x80, 0x7f], 4),
    ([0xf1, 0x80, 0x80, 0x80], 4),
    ([0xf3, 0xbf, 0xbf, 0xbf], 4),
    ([0xf4, 0x90, 0xff, 0xff], 2),
    ([0xf4, 0x8f, 0xbf, 0xff], 3),
    ([0xf4, 0x8f, 0xbf, 0xbf], 4),
    ([0xf5, 0x80, 0x80, 0x80], 4),
    ([0xf0, 0x9f, 0x92, 0xa9], 1),
    ([0xf0, 0x9f, 0x92, 0xa9], 2),
    ([0xf0, 0x9f, 0x92, 0xa9], 3),
    ([0xf0, 0x9f, 0x92, 0xa9], 4),
    ([0xf0, 0x9f, 0xff, 0xff], 2),
    ([0xf0, 0x9f, 0x92, 0xff], 3),
    ([0xf0, 0x9f, 0x92, 0xff], 4),
    ([0xe2, 0x82, 0xac, 0], 4),
    ([0xe2, 0x82, 0xff, 0xff], 2),
    ([0xe2, 0x82, 0xff, 0xff], 3),
    ([0, 0, 0, 0], 4),
    ([0xff, 0, 0, 0], 4),
];

/// Same independent framing oracle; decode the first complete scalar using
/// the standard character decoder, never arithmetic copied from the Rable implementation.
pub fn scalar_oracle(
    bytes: [u8; 4],
    used: u64,
    prefixes: &BTreeMap<(usize, u32), u64>,
) -> (u64, u8, u64) {
    let (width, status) = oracle(bytes, used, prefixes);
    let scalar = if status == 0 {
        let first = std::str::from_utf8(&bytes[..width as usize]).unwrap();
        let mut chars = first.chars();
        let scalar = u64::from(u32::from(chars.next().unwrap()));
        assert!(chars.next().is_none());
        scalar
    } else {
        0
    };
    (width, status, scalar)
}

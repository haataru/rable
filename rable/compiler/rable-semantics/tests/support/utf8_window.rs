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

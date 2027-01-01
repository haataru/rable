// Fixed opt-in physical line-exit smoke only. Reuses the same internally
// held-inode runner as the explicit original own line production seam.
use super::super::held_native::{Expected, Fixed, one};
use super::{SOURCE, checked, comparison_source};
use crate::o0::line_exit_linked::{FUEL, schedule};
use rable_semantics::{
    Stdin, bounded_line_reference::ReadOutcome, model_linux_pure_line_stdio_elf,
};
const CASES: [&str; 8] = [
    "\teof",                                   // empty EOF
    "0a\teof",                                 // empty LF
    "3931203932\teof",                         // partial EOF
    "39312039320a6e657874\teof",               // LF then unread suffix
    "3100320a\teof",                           // embedded NUL
    "31ff\teof",                               // non-UTF8 byte
    "2020202020202020202020202020202020\teof", // overflow
    "313233343536373841424344454647480a\teof", // full 16-octet LF
];
fn fixed_schedules(bytes: &[u8]) -> Vec<Expected> {
    let original = include_str!("../line_schedules.tsv");
    CASES
        .iter()
        .map(|row| {
            assert!(original.lines().any(|r| r == *row));
            let replies = schedule(row).unwrap();
            let [data @ .., ReadOutcome::Eof] = replies.as_slice() else {
                panic!("fixed original regular input EOF schedule differs")
            };
            let data = data
                .iter()
                .map(|r| match r {
                    ReadOutcome::Byte(n) => *n,
                    _ => panic!("fixed original input contains nonbyte reply"),
                })
                .collect::<Vec<_>>();
            assert!(data.len() <= 32);
            let reads = data
                .iter()
                .copied()
                .map(Stdin::Byte)
                .chain([Stdin::Eof])
                .collect::<Vec<_>>();
            let m = model_linux_pure_line_stdio_elf(bytes, FUEL, &reads).unwrap();
            let consumed = m
                .stream
                .reads
                .iter()
                .filter(|r| matches!(r, Stdin::Byte(_)))
                .count() as u64;
            Expected {
                data,
                status: m.stream.elf.exit,
                consumed,
                read_error: false,
            }
        })
        .collect()
}
fn preflight() -> Vec<(Fixed, Vec<Expected>)> {
    // Both complete original1,863-schedule actual-image gates and negative
    // challenges finish before any retained file can become executable.
    let images = [checked(SOURCE), checked(&comparison_source())];
    images
        .into_iter()
        .map(|bytes| {
            let expected = fixed_schedules(&bytes);
            (Fixed::stage(bytes, None).unwrap(), expected)
        })
        .collect()
}
#[test]
fn private_own_o0_line_exit_fixed_preflight_no_launch() {
    let all = preflight();
    assert_eq!(all.len(), 2);
    for (fixed, cases) in all {
        assert_eq!(cases.len(), CASES.len());
        fixed.check(0o400).unwrap();
    }
}
#[test]
#[ignore = "explicit fixed own line-exit native run only after complete linked-model preflight"]
fn private_own_o0_line_exit_fixed_native_opt_in() {
    let all = preflight();
    for (fixed, cases) in &all {
        for (i, expected) in cases.iter().enumerate() {
            one(fixed, i, expected).unwrap();
        }
    }
    for (fixed, _) in &all {
        fixed.check(0o400).unwrap();
    }
}

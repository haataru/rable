//! Test-only observation of the exact successful mutable-parameter effect
//! of the real pure typed fixture. This does not expose a new public entry
//! route or manufacture native effects.
use super::{Value, call_graph, invoke};
use std::collections::BTreeSet;

const SOURCE: &str = include_str!("../../../../examples/exclusive-subslices/window_update.rb");
const TRACE: &str = include_str!("../../../../tests/spec/exclusive-window-update/reference.trace");

fn bytes(hex: &str) -> Vec<u8> {
    if hex == "-" {
        return Vec::new();
    }
    assert_eq!(hex.len() % 2, 0);
    hex.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn slice(bytes: &[u8]) -> Value {
    Value::ExclusiveSlice(bytes.iter().copied().map(Value::U8).collect())
}

#[test]
fn candidate_actual_exclusive_post_sequences_match_independent_oracle() {
    let source = rable_syntax::parse(SOURCE).unwrap();
    let p = rable_mir::lower(&source).unwrap();
    let functions = call_graph(&p).expect("typed pure call graph");
    let mut counts = [0usize; 3];
    let mut lengths = [BTreeSet::new(), BTreeSet::new(), BTreeSet::new()];
    let mut replacement_statuses = BTreeSet::new();
    for row in TRACE.lines() {
        let fields: Vec<_> = row.split('|').collect();
        let [kind, before_hex, args, result, after_hex] = fields.as_slice() else {
            panic!("bad oracle row {row}");
        };
        let before = bytes(before_hex);
        let after = bytes(after_hex);
        assert_eq!(before.len(), after.len(), "{row}");
        let mut actuals = vec![slice(&before)];
        let arguments: Vec<u64> = args.split(',').map(|x| x.parse().unwrap()).collect();
        let (function, expected, column) = match *kind {
            "replace" => {
                let [lo, hi, offset, high, low] = arguments[..] else {
                    panic!("bad args {row}");
                };
                actuals.extend([
                    Value::U64(lo),
                    Value::U64(hi),
                    Value::U64(offset),
                    Value::U8(high.try_into().unwrap()),
                    Value::U8(low.try_into().unwrap()),
                ]);
                let result = result.parse::<u32>().unwrap();
                replacement_statuses.insert(result);
                ("replace_in_window", Value::U32(result), 0)
            }
            "empty" => {
                let [end] = arguments[..] else {
                    panic!("bad args {row}");
                };
                actuals.push(Value::U64(end));
                ("empty_window", Value::U64(result.parse().unwrap()), 1)
            }
            "marker" => {
                let [position] = arguments[..] else {
                    panic!("bad args {row}");
                };
                actuals.push(Value::U64(position));
                assert_eq!(*result, "-");
                ("copy_marker", Value::Unit, 2)
            }
            _ => panic!("bad operation {row}"),
        };
        let mut fuel = 100_000;
        let observed = invoke(&functions, functions[function], &actuals, &mut fuel, 1)
            .unwrap_or_else(|error| panic!("{row}: {error:?}"));
        assert_eq!(observed.value, expected, "{row}");
        // No abstract interpretation of the postcontract here. This is the
        // actual body-executed state exported by the concrete interpreter.
        assert_eq!(observed.exclusive, vec![(0, slice(&after))], "{row}");
        counts[column] += 1;
        lengths[column].insert(before.len());
    }
    assert_eq!(lengths[0], (0..=64).collect());
    assert_eq!(lengths[1], (0..=64).collect());
    assert_eq!(lengths[2], (1..=64).collect());
    assert!(replacement_statuses.contains(&65536));
    assert!(replacement_statuses.contains(&65537));
    assert!(replacement_statuses.iter().any(|&v| v < 65536));
    eprintln!(
        "{} replacement, {} empty, {} marker concrete post-state checks",
        counts[0], counts[1], counts[2]
    );
}

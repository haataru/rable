mod sorted_values;
use crate::sorted_values::SortedValues;
use crate::sorted_values::empty;
use crate::sorted_values::try_insert;
use crate::sorted_values::try_remove;
use crate::sorted_values::equal_range;
use crate::sorted_values::count_matches;

// A small batch report for signed fixed-unit measurements. The median
// is the lower central observation, not an arithmetic average.
struct Report {
    available:bool,
    samples:u64,
    minimum:i16,
    median:i16,
    median_index:u64,
    maximum:i16,
    match_first:u64,
    match_past:u64,
    matches:u64
}

#[verified]
#[total]
fn summarize(q:SortedValues<i16,const 4>, needle:i16, absent:i16) -> Report
    requires { q.used <= 4 }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.samples == old(q).used }
    ensures { result.available == (old(q).used > 0) }
    ensures { result.available ||
              (result.minimum == absent && result.median == absent && result.maximum == absent &&
               result.median_index == 0) }
    ensures { !result.available ||
              (result.median_index < old(q).used &&
               2 * result.median_index + 1 <= old(q).used &&
               old(q).used <= 2 * result.median_index + 2) }
    ensures { !result.available ||
              (result.minimum == old(q).cells[0] &&
               result.median == old(q).cells[result.median_index] &&
               result.maximum == old(q).cells[old(q).used - 1]) }
    ensures { result.match_first <= result.match_past && result.match_past <= old(q).used }
    ensures { result.matches == result.match_past - result.match_first }
    ensures { forall k:u64 in 0..4 {
        k >= result.match_first || old(q).cells[k] < needle
    } }
    ensures { forall k:u64 in 0..4 {
        k < result.match_first || k >= result.match_past || old(q).cells[k] == needle
    } }
    ensures { forall k:u64 in 0..4 {
        k < result.match_past || k >= old(q).used || needle < old(q).cells[k]
    } }
{
    let counted = count_matches::<i16,const 4>(q,needle);
    if q.used == 0 {
        return new Report { available:false, samples:0, minimum:absent,
            median:absent, median_index:0, maximum:absent, match_first:counted.first,
            match_past:counted.past, matches:counted.count };
    }
    let last:u64 = q.used - 1;
    let middle:u64 = last / 2;
    return new Report { available:true, samples:q.used, minimum:q.cells[0],
        median:q.cells[middle], median_index:middle, maximum:q.cells[last],
        match_first:counted.first, match_past:counted.past, matches:counted.count };
}

// A faulty measurement is discarded by value: remove the first active
// exact match, or deliberately use the inactive index q.used on absence.
#[verified]
#[total]
fn clean_one(q:SortedValues<i16,const 4>, faulty:i16) -> SortedValues<i16,const 4>
    requires { q.used <= 4 }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.used <= old(q).used && old(q).used <= result.used + 1 }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i > j || j >= result.used || result.cells[i] <= result.cells[j]
    } } }
    ensures { (result.used == old(q).used &&
               (forall k:u64 in 0..4 { k >= old(q).used || old(q).cells[k] != faulty })) ||
              (result.used + 1 == old(q).used &&
               (exists k:u64 in 0..4 { k < old(q).used && old(q).cells[k] == faulty })) }
    ensures { result.used != old(q).used ||
              (forall k:u64 in 0..4 { result.cells[k] == old(q).cells[k] }) }
    ensures { result.used == old(q).used ||
              (exists index:u64 in 0..4 {
                  index < old(q).used && old(q).cells[index] == faulty &&
                  (forall k:u64 in 0..4 { k >= index || old(q).cells[k] < faulty }) &&
                  (forall k:u64 in 0..4 {
                      (k >= index && k < result.used) || result.cells[k] == old(q).cells[k]
                  }) &&
                  (forall k:u64 in 0..4 {
                      k < index || k >= result.used || result.cells[k] == old(q).cells[k + 1]
                  })
              }) }
{
    let found = equal_range::<i16,const 4>(q,faulty);
    if found.first == found.past {
        let missing = try_remove::<i16,const 4>(q,q.used,faulty);
        assert(!missing.removed && missing.previous == faulty);
        return missing.state;
    }
    let removed = try_remove::<i16,const 4>(q,found.first,faulty);
    assert(removed.removed && removed.previous == faulty);
    return removed.state;
}

// Example data arrive in arbitrary order. A full buffer refuses the next
// measurement, which is an explicit capacity status rather than a dropped
// observation presented as successful.
#[verified]
#[total]
fn batch_one() -> Report
    ensures { result.available && result.samples == 3 && result.minimum == -5 &&
              result.median == 10 && result.median_index == 1 && result.maximum == 10 }
    ensures { result.match_first == 1 && result.match_past == 3 && result.matches == 2 }
{
    let q0 = empty::<i16,const 4>([0,0,0,0]);
    let a = try_insert::<i16,const 4>(q0,75);
    let b = try_insert::<i16,const 4>(a.state,-5);
    let c = try_insert::<i16,const 4>(b.state,10);
    let d = try_insert::<i16,const 4>(c.state,10);
    assert(a.accepted && b.accepted && c.accepted && d.accepted);
    let full = try_insert::<i16,const 4>(d.state,42);
    assert(!full.accepted && full.state.used == 4);
    let q = clean_one(full.state,75);
    let r = summarize(q,10,0);
    assert(r.available && r.samples == 3 && r.minimum == -5 &&
           r.median == 10 && r.median_index == 1 && r.maximum == 10);
    assert(r.match_first == 1 && r.match_past == 3 && r.matches == 2);
    return r;
}

#[verified]
#[total]
fn batch_two() -> Report
    ensures { result.available && result.samples == 4 && result.minimum == -32768 &&
              result.median == 0 && result.median_index == 1 && result.maximum == 32767 }
    ensures { result.match_first == 2 && result.match_past == 2 && result.matches == 0 }
{
    let q0 = empty::<i16,const 4>([-99,-99,-99,-99]);
    let a = try_insert::<i16,const 4>(q0,-32768);
    let b = try_insert::<i16,const 4>(a.state,32767);
    let c = try_insert::<i16,const 4>(b.state,0);
    let d = try_insert::<i16,const 4>(c.state,100);
    assert(a.accepted && b.accepted && c.accepted && d.accepted);
    // Trying to remove an absent value must not change this batch.
    let q = clean_one(d.state,7);
    let r = summarize(q,7,-99);
    assert(r.available && r.samples == 4 && r.minimum == -32768 &&
           r.median == 0 && r.median_index == 1 && r.maximum == 32767);
    assert(r.match_first == 2 && r.match_past == 2 && r.matches == 0);
    return r;
}

#[verified]
#[total]
fn empty_batch() -> Report
    ensures { !result.available && result.samples == 0 && result.minimum == -99 &&
              result.median == -99 && result.median_index == 0 && result.maximum == -99 }
    ensures { result.match_first == 0 && result.match_past == 0 && result.matches == 0 }
{
    let q0 = empty::<i16,const 4>([10,10,10,10]);
    let q = clean_one(q0,10);
    // Initialized inactive cells must not count as real observations.
    let r = summarize(q,10,-99);
    assert(!r.available && r.samples == 0 && r.minimum == -99 &&
           r.median == -99 && r.median_index == 0 && r.maximum == -99);
    assert(r.match_first == 0 && r.match_past == 0 && r.matches == 0);
    return r;
}

// Compact deterministic report without host I/O:
// bits 0..7   retained samples, 8..15 exact matches
// bits 16..31 batch-one median biased by 32768
// bits 32..47 batch-two median biased by 32768
// bits 48..63 global nonempty measurement range width
// The empty batch contributes zero counts, not its default extrema.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 18446603338369335815 }
{
    let a = batch_one();
    let b = batch_two();
    let e = empty_batch();
    assert(a.available && b.available && !e.available);
    let samples:u64 = a.samples + b.samples + e.samples;
    let matches:u64 = a.matches + b.matches + e.matches;
    let ma:u64 = cast::<u64>(cast::<i32>(a.median) + 32768);
    let mb:u64 = cast::<u64>(cast::<i32>(b.median) + 32768);
    let mut smallest:i16 = a.minimum;
    if b.minimum < smallest { smallest = b.minimum; }
    let mut largest:i16 = a.maximum;
    if b.maximum > largest { largest = b.maximum; }
    let width:u64 = cast::<u64>(cast::<i32>(largest) - cast::<i32>(smallest));
    return samples + matches * 256 + ma * 65536 + mb * 4294967296 +
           width * 281474976710656;
}

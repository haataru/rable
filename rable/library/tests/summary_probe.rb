mod summary;
use crate::summary::Summary;
use crate::summary::one;
use crate::summary::merge;

// Ordinary ABI adapter for accumulated summaries and one new observation.
#[verified]
#[total]
fn append_probe(count:u64, sum:u64, minimum:u64, maximum:u64, value:u64, field:u64) -> u64 {
    if minimum > maximum || maximum > sum || (count == 0 && sum > 0) { return 0; }
    let previous = new Summary { count:count, sum:sum, minimum:minimum, maximum:maximum };
    let next = merge(previous, one(value));
    if field == 0 {
        if next.accepted { return 1; }
        return 0;
    }
    if field == 1 { return next.state.count; }
    if field == 2 { return next.state.sum; }
    if field == 3 { return next.state.minimum; }
    return next.state.maximum;
}

#[verified]
#[total]
fn batch_probe(a:u64, b:u64, c:u64, d:u64, field:u64) -> u64 {
    let x = merge(one(a),one(b));
    let y = merge(one(c),one(d));
    if !x.accepted || !y.accepted { return 0; }
    let both = merge(x.state,y.state);
    if !both.accepted { return 0; }
    if field == 0 { return 1; }
    if field == 1 { return both.state.count; }
    if field == 2 { return both.state.sum; }
    if field == 3 { return both.state.minimum; }
    return both.state.maximum;
}

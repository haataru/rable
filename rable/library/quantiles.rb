// Nearest-rank percentile of a nonempty sorted sample (no interpolation).
use crate::sorted_values::SortedValues;

pub struct Quantile<T> { index:u64, value:T }

// Keep the verifier in linear arithmetic inside each bounded count case.
#[verified]
#[total]
fn scaled_count(count:u64, percent:u64) -> u64
    requires { count > 0 && count <= 8 && percent > 0 && percent <= 100 }
    ensures { forall n:u64 in 0..9 { n != count || result == n * percent } }
    ensures { result > 0 && result <= count * 100 }
{
    if count == 1 { return percent; }
    if count == 2 { return 2 * percent; }
    if count == 3 { return 3 * percent; }
    if count == 4 { return 4 * percent; }
    if count == 5 { return 5 * percent; }
    if count == 6 { return 6 * percent; }
    if count == 7 { return 7 * percent; }
    assert(count == 8);
    return 8 * percent;
}

#[verified]
#[total]
fn rank_for(count:u64, percent:u64) -> u64
    requires { count > 0 && count <= 8 && percent > 0 && percent <= 100 }
    ensures { result < count }
    ensures { forall n:u64 in 0..9 { n != count ||
        (result * 100 < n * percent && n * percent <= (result + 1) * 100)
    } }
{
    let product:u64 = scaled_count(count, percent);
    return (product - 1) / 100;
}

#[verified]
#[total]
pub fn nearest_rank<T,const N:u64>(q:SortedValues<T,const N>, percent:u64) -> Quantile<T>
    requires { q.used > 0 && q.used <= N && N <= 8 }
    requires { percent >= 1 && percent <= 100 }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.index < old(q).used }
    ensures { forall n:u64 in 0..9 { n != old(q).used ||
        (result.index * 100 < n * percent && n * percent <= (result.index + 1) * 100)
    } }
    ensures { result.value == old(q).cells[result.index] }
    ensures { forall k:u64 in 0..N {
        (k > result.index || old(q).cells[k] <= result.value) &&
        (k < result.index || k >= old(q).used || result.value <= old(q).cells[k])
    } }
{
    // At an exact percentage boundary the observed rank does not round up.
    let index:u64 = rank_for(q.used, percent);
    assert(index < N);
    return new Quantile<T> { index:index, value:q.cells[index] };
}

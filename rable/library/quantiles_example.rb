mod sorted_values;
mod quantiles;
use crate::sorted_values::SortedValues;
use crate::quantiles::nearest_rank;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 95 }
{
    let samples = new SortedValues<i16,const 4> { cells:[-9,3,95,-100], used:3 };
    let p50 = nearest_rank::<i16,const 4>(samples,50);
    let p95 = nearest_rank::<i16,const 4>(samples,95);
    assert(p50.index == 1 && p50.value == 3 && p95.index == 2 && p95.value == 95);
    return cast::<u64>(p95.value);
}

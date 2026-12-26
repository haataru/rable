mod outcome;
mod sorted_values;
mod range_query;
use crate::outcome::Option;
use crate::sorted_values::SortedValues;
use crate::sorted_values::CountedRange;
use crate::range_query::count_closed;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 234 }
{
    let q = new SortedValues<i16,const 8> { cells:[-10,-9,0,3,3,100,-100,0], used:6 };
    let hits = count_closed::<i16,const 8>(q,0,3);
    match hits {
        Option::<CountedRange>::None => { return 0; },
        Option::<CountedRange>::Some(r) => {
            assert(r.first == 2 && r.past == 5 && r.count == 3);
            return r.first * 100 + r.count * 10 + r.past - 1;
        },
    }
}

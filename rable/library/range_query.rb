use crate::outcome::Option;
use crate::sorted_values::CountedRange;
use crate::sorted_values::SortedValues;
use crate::sorted_values::lower_bound;
use crate::sorted_values::upper_bound;

// Search a closed interval of values; the returned *indices* are half-open.
// Reversed endpoints have no range. A valid interval may have zero hits.
#[verified]
#[total]
pub fn count_closed<T,const N:u64>(q:SortedValues<T,const N>, low:T, high:T) -> Option<CountedRange>
    requires { q.used <= N && N <= 8 }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { is_variant(result,Option::<CountedRange>::Some) == (low <= high) }
    ensures { is_variant(result,Option::<CountedRange>::None) == (low > high) }
    ensures { !is_variant(result,Option::<CountedRange>::Some) ||
        (payload(result,Option::<CountedRange>::Some,0).first <= payload(result,Option::<CountedRange>::Some,0).past &&
         payload(result,Option::<CountedRange>::Some,0).past <= old(q).used &&
         payload(result,Option::<CountedRange>::Some,0).count ==
             payload(result,Option::<CountedRange>::Some,0).past - payload(result,Option::<CountedRange>::Some,0).first) }
    ensures { !is_variant(result,Option::<CountedRange>::Some) || forall k:u64 in 0..N {
        (k >= payload(result,Option::<CountedRange>::Some,0).first || old(q).cells[k] < low) &&
        (k < payload(result,Option::<CountedRange>::Some,0).first ||
         k >= payload(result,Option::<CountedRange>::Some,0).past ||
         (low <= old(q).cells[k] && old(q).cells[k] <= high)) &&
        (k < payload(result,Option::<CountedRange>::Some,0).past ||
         k >= old(q).used || high < old(q).cells[k])
    } }
{
    if low > high { return Option::<CountedRange>::None; }
    let first:u64 = lower_bound::<T,const N>(q,low);
    let past:u64 = upper_bound::<T,const N>(q,high);
    return Option::<CountedRange>::Some(new CountedRange { first:first, past:past, count:past-first });
}

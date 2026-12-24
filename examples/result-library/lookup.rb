use crate::stdlib::option::Option;
use crate::stdlib::option::some;
use crate::stdlib::option::none;

// Unlike an indexing routine with an index precondition, this API handles
// every index, returning None past the checked logical extent.
#[verified]
#[total]
pub fn get(data: &[i64], i: u64) -> Option<i64>
    ensures { is_variant(result, Option::<i64>::Some) == (i < (*data).len()) }
    ensures { !is_variant(result, Option::<i64>::Some) || payload(result, Option::<i64>::Some, 0) == old(*data)[i] }
{
    if i < (*data).len() {
        return some::<i64>((*data)[i]);
    }
    return none::<i64>();
}

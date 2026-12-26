mod sorted_values;
mod outcome;
mod range_query;
use crate::outcome::Option;
use crate::sorted_values::CountedRange;
use crate::sorted_values::SortedValues;
use crate::range_query::count_closed;

// Signed/unsigned entry points share exactly the same probe.
#[verified]
#[total]
fn inspect<T>(a:T,b:T,used:u64,low:T,high:T,field:u64) -> u64 {
    if a > b || used > 8 { return 0; }
    // When the last cell is inactive it need not be sorted.
    let mut tail:T = a;
    if used == 8 { tail = b; }
    let q = new SortedValues<T,const 8> { cells:[a,a,a,b,b,b,b,tail], used:used };
    let choice = count_closed::<T,const 8>(q,low,high);
    match choice {
        Option::<CountedRange>::None => {
            if field == 0 { return 0; }
            return 18446744073709551615;
        },
        Option::<CountedRange>::Some(r) => {
            if field == 0 { return 1; }
            if field == 1 { return r.first; }
            if field == 2 { return r.past; }
            return r.count;
        },
    }
}

#[verified]
#[total]
fn inspect_signed(a:i64,b:i64,used:u64,low:i64,high:i64,field:u64) -> u64 {
    return inspect::<i64>(a,b,used,low,high,field);
}

#[verified]
#[total]
fn inspect_unsigned(a:u64,b:u64,used:u64,low:u64,high:u64,field:u64) -> u64 {
    return inspect::<u64>(a,b,used,low,high,field);
}

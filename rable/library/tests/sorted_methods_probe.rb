mod sorted_values;
use crate::sorted_values::SortedValues;
use crate::sorted_values::count_matches;

#[verified]
#[total]
fn select_field(a:u64, b:u64, used:u64, needle:u64, field:u64) -> u64 {
    if a > b || used > 8 { return 0; }
    let samples:SortedValues<u64,const 8> = new SortedValues<u64,const 8> {
        cells:[0,0,a,a,b,b,18446744073709551615,18446744073709551615], used:used
    };
    let method = samples.count_matches(needle);
    let free = count_matches::<u64,const 8>(samples,needle);
    assert(method.first == free.first && method.past == free.past && method.count == free.count);
    if field == 0 { return method.first; }
    if field == 1 { return method.past; }
    return method.count;
}

mod sorted_values;
mod quantiles;
use crate::sorted_values::SortedValues;
use crate::quantiles::nearest_rank;

#[verified]
#[total]
fn select_field(a:u64, b:u64, used:u64, percent:u64, field:u64) -> u64 {
    if a > b || used == 0 || used > 8 || percent == 0 || percent > 100 { return 0; }
    let q = new SortedValues<u64,const 8> {
        cells:[0,0,a,a,b,b,18446744073709551615,18446744073709551615], used:used
    };
    let choice = nearest_rank::<u64,const 8>(q,percent);
    if field == 0 { return choice.index; }
    return choice.value;
}

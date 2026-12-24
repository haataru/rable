// General four-element lower_bound. Duplicates are allowed.
#[verified]
#[total]
fn lower_bound4(table: [i64; 4], needle: i64) -> i64
    requires { table[0] <= table[1] && table[1] <= table[2] && table[2] <= table[3] }
    ensures { 0 <= result && result <= 4 }
    ensures { forall k: i64 in 0..result { table[k] < needle } }
    ensures { forall k: i64 in result..4 { table[k] >= needle } }
{
    let mut lo: i64 = 0;
    let mut hi: i64 = 4;
    while lo < hi
        invariant { 0 <= lo && lo <= hi && hi <= 4 }
        invariant { forall k: i64 in 0..lo { table[k] < needle } }
        invariant { forall k: i64 in hi..4 { table[k] >= needle } }
        decreases { hi - lo }
    {
        let mid: i64 = lo + (hi - lo) / 2;
        if table[mid] < needle { lo = mid + 1; }
        else { hi = mid; }
    }
    return lo;
}

// Fixed sorted table; compute the first index at which 6 could be inserted.
// There is no MIR call ABI yet; this is a standalone executable witness.
#[verified]
#[total]
fn main() -> i64
    ensures { result == 3 }
{
    let table: [i64; 4] = [2, 3, 5, 7];
    let mut lo: i64 = 0;
    let mut hi: i64 = 4;
    while lo < hi
        invariant { 0 <= lo && lo <= hi && hi <= 4 }
        invariant { lo <= 3 && 3 <= hi }
        decreases { hi - lo }
    {
        let mid: i64 = lo + (hi - lo) / 2;
        if table[mid] < 6 {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

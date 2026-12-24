// Pure range operations over borrowed bytes. Absence of a valid half-open
// interval is an ordinary false result with the input exactly unchanged.
// The explicit small proof profile permits a straight-line bounded
// algorithm: no snapshots, temporary slices, allocation, or escaping loans.

#[verified]
#[total]
pub fn fill_range(dst: &mut [u8], start: u64, end: u64, value: u8) -> bool
    requires { (*dst).len() <= 8 }
    ensures { (*dst).len() == old(*dst).len() }
    ensures { result == (start <= end && end <= old(*dst).len()) }
    ensures { !result || (forall k: u64 in start..end { (*dst)[k] == value }) }
    ensures { !result || (forall k: u64 in 0..start { (*dst)[k] == old(*dst)[k] }) }
    ensures { !result || (forall k: u64 in end..old(*dst).len() { (*dst)[k] == old(*dst)[k] }) }
    ensures { result || (forall k: u64 in 0..old(*dst).len() { (*dst)[k] == old(*dst)[k] }) }
{
    let n: u64 = (*dst).len();
    if start > end || end > n { return false; }
    let count: u64 = end - start;
    if count == 0 { return true; }
    (*dst)[start] = value;
    if count == 1 { return true; }
    (*dst)[start + 1] = value;
    if count == 2 { return true; }
    (*dst)[start + 2] = value;
    if count == 3 { return true; }
    (*dst)[start + 3] = value;
    if count == 4 { return true; }
    (*dst)[start + 4] = value;
    if count == 5 { return true; }
    (*dst)[start + 5] = value;
    if count == 6 { return true; }
    (*dst)[start + 6] = value;
    if count == 7 { return true; }
    (*dst)[start + 7] = value;
    return true;
}

#[verified]
#[total]
pub fn reverse_range(dst: &mut [u8], start: u64, end: u64) -> bool
    requires { (*dst).len() <= 4 }
    ensures { (*dst).len() == old(*dst).len() }
    ensures { result == (start <= end && end <= old(*dst).len()) }
    ensures { !result || (forall k: u64 in start..end { (*dst)[k] == old(*dst)[end - 1 - (k - start)] }) }
    ensures { !result || (forall k: u64 in 0..start { (*dst)[k] == old(*dst)[k] }) }
    ensures { !result || (forall k: u64 in end..old(*dst).len() { (*dst)[k] == old(*dst)[k] }) }
    ensures { result || (forall k: u64 in 0..old(*dst).len() { (*dst)[k] == old(*dst)[k] }) }
{
    let n: u64 = (*dst).len();
    if start > end || end > n { return false; }
    let count: u64 = end - start;
    if count < 2 { return true; }
    // All nontrivial intervals in an extent of at most four have one
    // of six endpoint pairs. Fixed indices keep each symbolic store small.
    if start == 0 {
        if end == 2 {
            let a: u8 = (*dst)[0];
            let b: u8 = (*dst)[1];
            (*dst)[0] = b;
            (*dst)[1] = a;
        } else {
            if end == 3 {
                let a: u8 = (*dst)[0];
                let b: u8 = (*dst)[2];
                (*dst)[0] = b;
                (*dst)[2] = a;
            } else {
                let a: u8 = (*dst)[0];
                let b: u8 = (*dst)[1];
                let c: u8 = (*dst)[2];
                let d: u8 = (*dst)[3];
                (*dst)[0] = d;
                (*dst)[1] = c;
                (*dst)[2] = b;
                (*dst)[3] = a;
            }
        }
    } else {
        if start == 1 {
            if end == 3 {
                let a: u8 = (*dst)[1];
                let b: u8 = (*dst)[2];
                (*dst)[1] = b;
                (*dst)[2] = a;
            } else {
                let a: u8 = (*dst)[1];
                let b: u8 = (*dst)[3];
                (*dst)[1] = b;
                (*dst)[3] = a;
            }
        } else {
            let a: u8 = (*dst)[2];
            let b: u8 = (*dst)[3];
            (*dst)[2] = b;
            (*dst)[3] = a;
        }
    }
    return true;
}

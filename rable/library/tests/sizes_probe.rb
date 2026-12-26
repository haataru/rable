mod sizes;
use crate::sizes::round_up;

// The scalar object ABI accepts two canonical u64 arguments. Unit zero is
// not an admitted call of round_up; these total wrappers select a sentinel.
#[verified]
#[total]
fn units(bytes:u64, unit:u64) -> u64 {
    if unit == 0 { return 0; }
    return round_up(bytes,unit).units;
}

#[verified]
#[total]
fn rounded(bytes:u64, unit:u64) -> u64 {
    if unit == 0 { return 0; }
    return round_up(bytes,unit).bytes;
}

#[verified]
#[total]
fn fits(bytes:u64, unit:u64) -> bool {
    if unit == 0 { return false; }
    return round_up(bytes,unit).fits;
}

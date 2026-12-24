struct Wide {
    signed_value: i8,
    small_count: u8,
    active: bool,
    offset: u16,
    sequence: u32,
    epoch: u64,
    fallback: i64,
    valid: bool
}

// Hidden result slot plus eight flattened fields cross the six-register ABI.
#[verified]
#[total]
fn copy(r: Wide) -> Wide
    ensures { result.signed_value == old(r).signed_value }
    ensures { result.small_count == old(r).small_count }
    ensures { result.active == old(r).active }
    ensures { result.offset == old(r).offset }
    ensures { result.sequence == old(r).sequence }
    ensures { result.epoch == old(r).epoch }
    ensures { result.fallback == old(r).fallback }
    ensures { result.valid == old(r).valid }
{
    return r;
}

#[verified]
fn main() -> i64
    ensures { result == -17 }
{
    let r: Wide = new Wide {
        fallback: -17,
        valid: true,
        epoch: 18446744073709551615,
        sequence: 4294967295,
        offset: 65535,
        active: true,
        small_count: 250,
        signed_value: -7
    };
    let v: Wide = copy(r);
    if v.valid && v.active && v.signed_value == -7 && v.small_count == 250 &&
       v.offset == 65535 && v.sequence == 4294967295 &&
       v.epoch == 18446744073709551615 {
        return v.fallback;
    } else {
        return 1;
    }
}

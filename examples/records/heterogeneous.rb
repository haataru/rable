struct Reading {
    signed_value: i8,
    small_count: u8,
    active: bool,
    offset: u16,
    sequence: u32,
    epoch: u64,
    fallback: i64,
    valid: bool
}

// Eight words in declaration order, spanning the register and stack ABI.
#[verified]
#[total]
fn inspect(r: Reading) -> i64
    requires { r.signed_value == -7 }
    requires { r.small_count == 250 }
    requires { r.active }
    requires { r.offset == 65535 }
    requires { r.sequence == 4294967295 }
    requires { r.epoch == 18446744073709551615 }
    requires { r.valid }
    ensures { result == old(r).fallback }
{
    if r.valid && r.active && r.signed_value == -7 && r.small_count == 250 &&
       r.offset == 65535 && r.sequence == 4294967295 &&
       r.epoch == 18446744073709551615 {
        return r.fallback;
    } else {
        return 1;
    }
}

#[verified]
fn main() -> i64
    ensures { result == -17 }
{
    let sample: Reading = new Reading {
        fallback: -17,
        valid: true,
        epoch: 18446744073709551615,
        sequence: 4294967295,
        offset: 65535,
        active: true,
        small_count: 250,
        signed_value: -7
    };
    return inspect(sample);
}

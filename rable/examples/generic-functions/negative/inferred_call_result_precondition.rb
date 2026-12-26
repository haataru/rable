#[verified]
#[total]
fn checked_reading(raw: i16) -> i16
    requires { raw >= 0 }
    ensures { result == old(raw) }
{
    return raw;
}

#[verified]
#[total]
fn keep<T>(sample: T) -> T ensures { result == old(sample) } {
    return sample;
}

#[verified]
#[total]
fn main() -> i16 {
    let sample = checked_reading(-1);
    return keep(sample);
}

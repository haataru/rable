struct Sample<T> { value: T }

#[verified]
#[total]
fn reading(raw: i16) -> Sample<i16>
    ensures { result.value == old(raw) }
{
    return new Sample<i16> { value: raw };
}

#[verified]
#[total]
fn value<T>(sample: Sample<T>) -> T
    ensures { result == old(sample).value }
{
    return sample.value;
}

#[verified]
#[total]
fn main() -> i16 ensures { result == 42 } {
    let sample = reading(42);
    return value(sample);
}

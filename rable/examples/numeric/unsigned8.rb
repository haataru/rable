// Fixed-width elements and scalar arguments travel across the internal ABI.
#[verified]
#[total]
fn pick(values: [u8; 7], i: u64) -> u8
    requires { i < values.len() }
    ensures { result == values[i] }
{
    return values[i];
}

#[verified]
fn main() -> u8
    ensures { result == 255 }
{
    let values: [u8; 7] = [1, 2, 3, 4, 5, 6, 250];
    let last: u8 = pick(values, 6);
    return last + 5;
}

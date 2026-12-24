#[verified] #[total]
fn replace(p: &mut u8, value: u8) -> u8
    ensures { result == old(*p) && *p == value }
{
    let previous: u8 = *p;
    *p = value;
    return previous;
}

#[verified] #[total]
fn forward(p: &mut u8, value: u8) -> u8
    ensures { result == old(*p) && *p == value }
{
    return replace(p, value);
}

#[verified] #[total]
fn read(p: &u8) -> u8 ensures { result == *p } { return *p; }

#[verified]
fn main() -> u8 ensures { result == 42 } {
    let mut slot: u8 = 5;
    let untouched: u8 = 7;
    let previous = forward(&mut slot, 30);
    return previous + read(&slot) + read(&untouched);
}

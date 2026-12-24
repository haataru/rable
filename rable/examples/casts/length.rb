#[verified]
#[total]
fn array_length(data: [u8; 4]) -> u32
    ensures { result == cast::<u32>(data.len()) }
{
    return cast::<u32>(len(data));
}

#[verified]
fn main() -> u32
    ensures { result == 4 }
{
    let data: [u8; 4] = [1, 2, 3, 4];
    return array_length(data);
}

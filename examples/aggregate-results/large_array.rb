#[verified]
#[total]
fn copy16(a: [u16; 16]) -> [u16; 16]
    ensures { forall i: i64 in 0..16 { result[i] == old(a)[i] } }
{
    return a;
}

#[verified]
fn main() -> u16
    ensures { result == 65535 }
{
    let source: [u16; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 65535];
    return copy16(source)[15];
}

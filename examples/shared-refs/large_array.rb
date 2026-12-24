#[verified]
#[total]
fn read_last(r: &[u16; 20]) -> u16
    ensures { result == old(*r)[19] }
{
    if (*r).len() == 20 {
        return (*r)[19];
    } else {
        return 0;
    }
}

#[verified]
fn main() -> u16
    ensures { result == 65535 }
{
    // A reference occupies one internal ABI word, not 20 flattened words.
    let data: [u16; 20] = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,65535];
    return read_last(&data);
}

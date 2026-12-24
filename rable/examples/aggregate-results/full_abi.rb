// Exactly 32 internal ABI words: result slot pointer + 16 + 15.
#[verified]
#[total]
fn last_mix(a: [u8; 16], b: [u8; 15]) -> [u8; 1]
    requires { a[0] + b[14] <= 255 }
    ensures { result[0] == a[0] + b[14] }
{
    return [a[0] + b[14]];
}

#[verified]
fn main() -> u8
    ensures { result == 42 }
{
    let a: [u8;16] = [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1];
    let b: [u8;15] = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,30];
    return last_mix(a,b)[0];
}

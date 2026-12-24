#[verified]
fn main()->u64 ensures {result==42} {
    let mut values:[u64;1]=[42];
    for i:u64 in 3..2 invariant {false} {
        values[i]=0;
    }
    return values[0];
}

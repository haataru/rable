#[verified]
#[total]
fn main() -> u64
    ensures { result == 2 }
{
    let data: [u64; 4] = [7, 1, 1, 9];
    let s: &[u64] = &data[1..3];
    let mut i: u64 = 0;
    let mut sum: u64 = 0;
    while i < s.len()
        invariant { i <= s.len() }
        invariant { sum == i }
        invariant { forall k: u64 in 0..s.len() { s[k] == 1 } }
        decreases { s.len() - i }
    {
        sum = sum + s[i];
        i = i + 1;
    }
    return sum;
}

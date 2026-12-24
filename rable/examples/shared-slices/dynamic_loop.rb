#[verified]
#[total]
fn count_ones(r: &[u64]) -> u64
    requires { (*r).len() <= 4 }
    requires { forall k: u64 in 0..(*r).len() { (*r)[k] == 1 } }
    ensures { result == old(*r).len() }
{
    let mut i: u64 = 0;
    let mut count: u64 = 0;
    while i < (*r).len()
        invariant { i <= (*r).len() }
        invariant { count == i }
        decreases { (*r).len() - i }
    {
        count = count + (*r)[i];
        i = i + 1;
    }
    return count;
}

#[verified]
fn main() -> u64
    ensures { result == 3 }
{
    let data: [u64; 5] = [9, 1, 1, 1, 8];
    return count_ones(&data[1..4]);
}

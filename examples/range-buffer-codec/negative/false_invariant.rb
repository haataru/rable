#[total]
fn wrong(x:u64)
    requires { x == 4 }
{
    for i:u64 in x..x
        invariant { i == 0 }
    {}
}

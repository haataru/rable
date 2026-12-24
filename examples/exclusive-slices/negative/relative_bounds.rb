#[verified]
#[total]
fn unsafe_relative(r: &mut [i64], i: u64)
    requires { (*r).len() == 2 && i == 2 }
{
    (*r)[i] = 42;
}

#[verified]
fn main() -> i64 { return 0; }

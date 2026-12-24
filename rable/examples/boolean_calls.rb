#[verified]
#[total]
fn next_page(n: u64) -> u64
    requires { n < 100 }
    ensures { result == n + 1 }
{
    return n + 1;
}

#[verified]
#[total]
fn is_nonzero(n: u64) -> bool
    ensures { result == (n > 0) }
{
    return n > 0;
}

#[verified]
#[total]
fn main() -> i64
    ensures { result == 0 }
{
    let page: u64 = next_page(6);
    let valid: bool = is_nonzero(page);
    if valid {
        return 0;
    } else {
        return 1;
    }
}

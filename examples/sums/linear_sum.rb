enum Maybe { None, Some(i64) }

#[verified]
#[total]
fn wrap(x: i64) -> Maybe
    ensures { result == Maybe::Some(old(x)) }
{
    return Maybe::Some(x);
}

#[verified]
fn main() -> i64
    ensures { result == 12 }
{
    match wrap(12) {
        Maybe::None => { return 0; },
        Maybe::Some(v) => { return v; },
    }
}

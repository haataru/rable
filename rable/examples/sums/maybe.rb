enum Maybe { None, Some(i64) }

#[verified]
#[total]
fn nonnegative(x: i64) -> Maybe
    ensures { x >= 0 || is_variant(result, Maybe::None) }
    ensures { x < 0 || (is_variant(result, Maybe::Some) && payload(result, Maybe::Some, 0) == old(x)) }
{
    if x < 0 {
        return Maybe::None;
    } else {
        return Maybe::Some(x);
    }
}

#[verified]
#[total]
fn value(m: Maybe) -> i64
    ensures { !is_variant(m, Maybe::Some) || result == payload(m, Maybe::Some, 0) }
    ensures { !is_variant(m, Maybe::None) || result == 0 }
{
    match m {
        Maybe::None => { return 0; },
        Maybe::Some(v) => { return v; },
    }
}

#[verified]
fn main() -> i64
    ensures { result == 12 }
{
    return value(nonnegative(-3)) + value(nonnegative(12));
}

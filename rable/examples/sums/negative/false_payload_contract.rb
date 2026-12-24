enum Maybe { None, Some(i64) }
#[verified]
#[total]
fn broken(m: Maybe) -> Maybe
    requires { is_variant(m, Maybe::Some) && payload(m, Maybe::Some, 0) == 7 }
    ensures { is_variant(result, Maybe::Some) && payload(result, Maybe::Some, 0) == 8 }
{
    return m;
}
fn main() -> i64 { return 0; }

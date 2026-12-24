enum Result<T, E> { Ok(T), Err(E) }

#[verified]
#[total]
fn wrong(x: i64) -> Result<i64, bool>
    ensures { is_variant(result, Result::<i64, bool>::Ok) }
    ensures { payload(result, Result::<i64, bool>::Ok, 0) == x }
{
    return Result::<i64, bool>::Ok(0);
}

#[verified]
fn main() -> i64 { return 0; }

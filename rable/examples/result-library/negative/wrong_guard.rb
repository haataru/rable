enum Option<T> { None, Some(T) }

#[verified]
#[total]
fn wrong(value: Option<i64>) -> i64 {
    return payload(value, Option::<i64>::Some, 0);
}

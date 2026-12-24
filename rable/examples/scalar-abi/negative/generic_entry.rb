#[verified] #[total]
fn entry<T>(x: T) -> T { return x; }

#[verified] #[total]
fn wrapper(x: i64) -> i64 { return entry::<i64>(x); }

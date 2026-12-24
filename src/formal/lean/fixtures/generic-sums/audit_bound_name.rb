enum Choice<T> { Value(T) }
#[total]
fn invalid<Choice>(x:Choice)->i64 {
    let y=Choice::<i64>::Value(1);
    return 0;
}
fn main()->i64 { return invalid::<i64>(0); }

enum Result<T,E> { Ok(T), Err(E) }
fn main()->i64 {
    let r:Result<i64,bool> = Result::<i64>::Ok(1);
    return 0;
}

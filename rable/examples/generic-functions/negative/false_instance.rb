#[verified]
#[total]
fn bump<T>(x:T)->T
    requires { x <= 127 }
    ensures { result == x + 1 }
{
    return x + 1;
}
fn main()->i64 {
    let good: i64 = bump::<i64>(7);
    let bad: i8 = bump::<i8>(127);
    return good;
}

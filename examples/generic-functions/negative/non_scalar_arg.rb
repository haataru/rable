#[total] fn identity<T>(x:T)->T { return x; }
fn main()->i64 {
    let a:[i64;1] = identity::<[i64;1]>([1]);
    return a[0];
}

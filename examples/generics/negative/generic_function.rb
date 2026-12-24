// Generic functions now exist, but their type arguments remain scalar-only.
struct Box<T> { value: T }
#[total] fn identity<T>(x:T)->T { return x; }
fn main()->i64 {
    let box: Box<i64> = new Box<i64> {value: 1};
    let returned: Box<i64> = identity::<Box<i64>>(box);
    return returned.value;
}

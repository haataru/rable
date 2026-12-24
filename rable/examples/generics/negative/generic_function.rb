// Width matches, but the two materialized record types are nominally distinct.
struct Box<T> { value: T }
#[total] fn identity<T>(x:T)->T { return x; }
fn main()->i64 {
    let box: Box<i64> = new Box<i64> {value: 1};
    let returned: Box<i64> = identity::<Box<u64>>(box);
    return returned.value;
}

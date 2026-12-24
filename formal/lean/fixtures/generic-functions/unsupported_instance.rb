struct Box<T> {value:T}

#[verified] #[total]
fn identity<T>(x:T)->T { return x; }

#[verified]
fn main()->i64 {
    return identity::<Box<i64>>(new Box<i64> {value:1}).value;
}

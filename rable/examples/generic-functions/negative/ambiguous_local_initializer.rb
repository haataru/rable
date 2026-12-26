#[total]
fn identity<T>(v:T)->T{return v;}
fn main()->u8 {
    let value=42;
    return identity(value);
}

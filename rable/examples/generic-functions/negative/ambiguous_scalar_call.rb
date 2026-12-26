#[total]
fn same<T>(x:T) -> T { return x; }
fn main() -> i16 {
    // The result type does not choose the parameter's representation.
    return same(1);
}

#[verified]
#[total]
fn same<T>(x:T) -> T ensures { result == old(x) } { return x; }
#[verified]
fn main() -> i16 ensures { result == 1 } {
    let x:i16=2;
    return same(x);
}

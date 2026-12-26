enum Outer { Wrapped(Inner), Failed(u16) }
enum Inner { None, Some(u8) }
#[verified]
#[total]
fn main() -> u8 {
    let x:Outer = Outer::Failed(7);
    let inner:Inner = payload(x, Outer::Wrapped, 0);
    return payload(inner, Inner::Some, 0);
}

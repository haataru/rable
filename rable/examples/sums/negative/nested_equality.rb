enum Outer { Wrapped(Inner), Failed(u16) }
enum Inner { None, Some(u8) }
fn main() -> bool {
    return Outer::Wrapped(Inner::Some(1)) == Outer::Wrapped(Inner::Some(1));
}

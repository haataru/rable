enum Outer { Wrapped(Inner) }
enum Inner { None, Some(u8) }
enum Other { None, Some(u8) }
fn main() -> u8 {
    let x = Outer::Wrapped(Other::Some(42));
    return 0;
}

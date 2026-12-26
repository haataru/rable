enum Inner { None, Some(u8) }
struct Record { value:Inner }
enum Outer { Wrapped(Record) }
fn main() -> u8 { return 0; }

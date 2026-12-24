struct L1 { value: i64 }
struct L2 { child: L1 }
struct L3 { child: L2 }
struct L4 { child: L3 }
struct L5 { child: L4 }
struct L6 { child: L5 }
struct L7 { child: L6 }
struct L8 { child: L7 }
struct L9 { child: L8 }
struct L10 { child: L9 }
#[verified]
fn main() -> i64 { return 0; }

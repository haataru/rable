struct First { x: i64 }
struct Second { x: i64 }
struct Outer { inner: First }
#[verified]
fn main() -> i64 {
    let bad: Outer = new Outer { inner: new Second { x: 42 } };
    return 0;
}

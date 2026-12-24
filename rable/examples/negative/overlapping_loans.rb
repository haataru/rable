// An exclusive loan and a shared loan may not coexist on the same local.
#[verified]
fn main() -> i64 {
    let mut x: i64 = 7;
    let writer: &mut i64 = &mut x;
    let reader: &i64 = &x;
    return *reader;
}

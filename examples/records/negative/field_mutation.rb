struct Point { x: i16 }
fn main() -> i16 {
    let p: Point = new Point { x: 1 };
    p.x = 2;
    return p.x;
}

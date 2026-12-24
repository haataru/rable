struct Point { x: i16, y: i16 }
fn main() -> i16 {
    let p: Point = new Point { x: true, y: 2 };
    return p.x;
}

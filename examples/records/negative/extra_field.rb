struct Point { x: i16, y: i16 }
fn main() -> i16 {
    let p: Point = new Point { x: 1, y: 2, z: 3 };
    return p.x;
}

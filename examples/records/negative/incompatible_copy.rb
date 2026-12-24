struct Point { x: i16 }
struct Pixel { x: i16 }
fn main() -> i16 {
    let mut p: Point = new Point { x: 1 };
    let px: Pixel = new Pixel { x: 2 };
    p = px;
    return p.x;
}

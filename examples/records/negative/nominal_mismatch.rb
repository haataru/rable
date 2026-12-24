struct Point { x: i16, y: i16 }
struct Pixel { x: i16, y: i16 }

#[verified]
#[total]
fn get(p: Point) -> i16 { return p.x; }

#[verified]
fn main() -> i16 {
    let v: Pixel = new Pixel { x: 1, y: 2 };
    return get(v);
}

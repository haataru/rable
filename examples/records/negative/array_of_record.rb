struct Point { x: i16 }
fn main() -> i16 {
    let values: [Point; 1] = [new Point { x: 1 }];
    return values[0].x;
}

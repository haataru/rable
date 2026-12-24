struct Marker<T> { active: bool }
#[total]
fn get(m: Marker<i8>) -> bool { return m.active; }
fn main() -> bool {
    let value: Marker<u8> = new Marker<u8> { active: true };
    return get(value);
}

struct Slot { value:u16 }
struct Other { value:u16 }
enum Option<T> { None, Some(T) }
#[total]
fn wrong() -> Option<Slot> {
    return Option::<Other>::Some(new Other { value:42 });
}

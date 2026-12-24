struct Slot { value:u16 }
enum Option<T> { None, Some(T) }
#[total]
fn wrong(x:Option<Slot>) -> u16 {
    return payload(x,Option::<Slot>::Some,0).value;
}

struct Slot { value:u16 }
enum Option<T> { None, Some(T) }
#[total]
fn wrong(x:Slot) -> u16
    requires { x.value == 7 }
    ensures { result == 42 }
{
    let mut slot:Slot = x;
    let saved:Option<Slot> = Option::<Slot>::Some(slot);
    slot.value = 42;
    return payload(saved,Option::<Slot>::Some,0).value;
}

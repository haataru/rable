struct Slot { value:u16 }
enum Option<T> { None, Some(T) }
#[total]
fn wrong(x:Slot) -> Option<Slot>
    requires { x.value == 7 }
    ensures { is_variant(result,Option::<Slot>::Some) }
    ensures { payload(result,Option::<Slot>::Some,0).value == 8 }
{
    return Option::<Slot>::Some(x);
}

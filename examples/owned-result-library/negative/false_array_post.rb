struct Slot { value:u16 }
enum Option<T> { None, Some(T) }
#[total]
fn wrong(x:[Slot;2]) -> Option<[Slot;2]>
    requires { x[1].value == 9 }
    ensures { is_variant(result,Option::<[Slot;2]>::Some) }
    ensures { payload(result,Option::<[Slot;2]>::Some,0)[1].value == 8 }
{
    return Option::<[Slot;2]>::Some(x);
}

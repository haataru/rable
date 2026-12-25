mod values;
use crate::values::Pick as Choose;
use crate::values::Pick as Keep;
use crate::values::Reading;
use crate::values::ReadingPick;

#[verified]
#[total]
fn first<T:Choose>(a:T,b:T) -> T
    ensures { result == old(a) }
{
    return <T as Choose>::pick(a,b);
}

#[verified]
#[total]
fn forward<U:Keep>(a:U,b:U) -> U
    ensures { result == old(a) }
{
    return first::<U>(a,b);
}

#[verified]
#[total]
fn record_first<R:ReadingPick>(a:R,b:R) -> R
    ensures { result.value == old(a).value }
{
    return <R as ReadingPick>::pick(a,b);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 298 }
{
    let mut reading:Reading = new Reading{value:42};
    let other:Reading = new Reading{value:0};
    let saved:Reading = record_first::<Reading>(reading,other);
    reading.value = 0;
    if forward::<bool>(true,false) {
        return saved.value + forward::<u64>(256,0);
    }
    return 0;
}

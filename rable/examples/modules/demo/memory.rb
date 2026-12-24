mod identity;
use crate::memory::identity::identity as preserve;

pub struct Cell<T> { value: T }

#[verified]
#[total]
pub fn make<T>(x: T) -> Cell<T>
    ensures { result.value == old(x) }
{
    return new Cell<T> { value: preserve::<T>(x) };
}

use crate::outcome::Option;

// A value and the relative offset for the next step. This contains no
// reference, so it cannot keep a loan alive or escape the backing array.
pub struct SliceItem<T> { value:T, next:u64 }

// Stateless borrowed iterator step. Call with position 0, then use each
// returned next offset on the same view until None. No default element,
// no copy of the backing array, and no allocation. Arbitrarily large
// positions are safe exhaustion (including u64::MAX).
#[verified]
#[total]
pub fn next<T>(view:&[T], position:u64) -> Option<SliceItem<T>>
    ensures { is_variant(result,Option::<SliceItem<T>>::Some) == (position < old(*view).len()) }
    ensures { !is_variant(result,Option::<SliceItem<T>>::Some) ||
              payload(result,Option::<SliceItem<T>>::Some,0).value == old(*view)[position] }
    ensures { !is_variant(result,Option::<SliceItem<T>>::Some) ||
              (payload(result,Option::<SliceItem<T>>::Some,0).next == position + 1 &&
               position < payload(result,Option::<SliceItem<T>>::Some,0).next &&
               payload(result,Option::<SliceItem<T>>::Some,0).next <= old(*view).len()) }
{
    if position >= (*view).len() { return Option::<SliceItem<T>>::None; }
    return Option::<SliceItem<T>>::Some(new SliceItem<T>{value:(*view)[position],next:position+1});
}

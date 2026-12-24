use crate::outcome::Option;

// All backing cells are initialized ordinary values. The logical sequence
// begins at first and has used elements, wrapping once at capacity N.
// For N == 0 the only valid descriptor is first == used == 0.
pub struct BoundedDeque<T,const N:u64> { cells:[T;N], first:u64, used:u64 }

#[verified]
#[total]
pub fn empty<T,const N:u64>(backing:[T;N]) -> BoundedDeque<T,const N>
    ensures { result.first == 0 && result.used == 0 }
    ensures { forall k:u64 in 0..N { result.cells[k] == old(backing)[k] } }
{
    return new BoundedDeque<T,const N> { cells:backing, first:0, used:0 };
}

// Add to the older head's tail. Full is an exact no-op; an increased
// used count indicates success without inventing a default element.
#[verified]
#[total]
pub fn push_back<T,const N:u64>(q:BoundedDeque<T,const N>, item:T) -> BoundedDeque<T,const N>
    requires { q.used <= N && ((N == 0 && q.first == 0) || q.first < N) }
    ensures { result.first == old(q).first }
    ensures { result.used <= N }
    ensures { (old(q).used == N && result.used == old(q).used) ||
              (old(q).used < N && result.used == old(q).used + 1) }
    ensures { old(q).used == N ||
              (old(q).first + old(q).used < N &&
                result.cells[old(q).first + old(q).used] == item) ||
              (old(q).first + old(q).used >= N &&
                result.cells[old(q).first + old(q).used - N] == item) }
    ensures { forall k:u64 in 0..N {
        (old(q).used < N &&
         ((old(q).first + old(q).used < N && k == old(q).first + old(q).used) ||
          (old(q).first + old(q).used >= N && k == old(q).first + old(q).used - N))) ||
        result.cells[k] == old(q).cells[k]
    } }
    ensures { forall k:u64 in 0..N {
        k >= old(q).used ||
        (old(q).first + k < N &&
         result.cells[old(q).first + k] == old(q).cells[old(q).first + k]) ||
        (old(q).first + k >= N &&
         result.cells[old(q).first + k - N] == old(q).cells[old(q).first + k - N])
    } }
{
    let mut next:BoundedDeque<T,const N> = q;
    if next.used == N { return next; }
    let mut tail:u64 = next.first + next.used;
    if tail >= N { tail = tail - N; }
    next.cells[tail] = item;
    next.used = next.used + 1;
    return next;
}

// Add immediately before the old head. Full (including capacity zero)
// is a no-op; an empty-but-nonzero-capacity descriptor can wrap as well.
#[verified]
#[total]
pub fn push_front<T,const N:u64>(q:BoundedDeque<T,const N>, item:T) -> BoundedDeque<T,const N>
    requires { q.used <= N && ((N == 0 && q.first == 0) || q.first < N) }
    ensures { result.used <= N && ((N == 0 && result.first == 0) || result.first < N) }
    ensures { (old(q).used == N && result.used == old(q).used && result.first == old(q).first) ||
              (old(q).used < N && result.used == old(q).used + 1 &&
               ((old(q).first == 0 && result.first + 1 == N) ||
                (old(q).first > 0 && result.first + 1 == old(q).first))) }
    ensures { old(q).used == N || result.cells[result.first] == item }
    ensures { forall k:u64 in 0..N {
        (old(q).used < N && k == result.first) || result.cells[k] == old(q).cells[k]
    } }
    ensures { forall k:u64 in 0..N {
        k >= old(q).used ||
        (old(q).first + k < N &&
         result.cells[old(q).first + k] == old(q).cells[old(q).first + k]) ||
        (old(q).first + k >= N &&
         result.cells[old(q).first + k - N] == old(q).cells[old(q).first + k - N])
    } }
{
    let mut next:BoundedDeque<T,const N> = q;
    if next.used == N { return next; }
    if next.first == 0 { next.first = N - 1; }
    else { next.first = next.first - 1; }
    next.cells[next.first] = item;
    next.used = next.used + 1;
    return next;
}

// Optional logical position (not physical storage index). Even u64::MAX
// is an ordinary None before any index arithmetic.
#[verified]
#[total]
pub fn peek<T,const N:u64>(q:BoundedDeque<T,const N>, offset:u64) -> Option<T>
    requires { q.used <= N && ((N == 0 && q.first == 0) || q.first < N) }
    ensures { is_variant(result,Option::<T>::Some) == (offset < old(q).used) }
    ensures { !is_variant(result,Option::<T>::Some) ||
        (old(q).first + offset < N &&
         payload(result,Option::<T>::Some,0) == old(q).cells[old(q).first + offset]) ||
        (old(q).first + offset >= N &&
         payload(result,Option::<T>::Some,0) == old(q).cells[old(q).first + offset - N]) }
{
    if offset >= q.used { return Option::<T>::None; }
    let mut position:u64 = q.first + offset;
    if position >= N { position = position - N; }
    return Option::<T>::Some(q.cells[position]);
}

// Remove the first logical item. This is a value-only collection, and
// drops do not zero cells or release any resource.
#[verified]
#[total]
pub fn drop_front<T,const N:u64>(q:BoundedDeque<T,const N>) -> BoundedDeque<T,const N>
    requires { q.used <= N && ((N == 0 && q.first == 0) || q.first < N) }
    ensures { result.used <= N && ((N == 0 && result.first == 0) || result.first < N) }
    ensures { (old(q).used == 0 && result.used == 0 && result.first == old(q).first) ||
              (old(q).used > 0 && result.used + 1 == old(q).used &&
               ((old(q).first + 1 == N && result.first == 0) ||
                (old(q).first + 1 < N && result.first == old(q).first + 1))) }
    ensures { forall k:u64 in 0..N { result.cells[k] == old(q).cells[k] } }
{
    let mut next:BoundedDeque<T,const N> = q;
    if next.used == 0 { return next; }
    if next.first + 1 == N { next.first = 0; }
    else { next.first = next.first + 1; }
    next.used = next.used - 1;
    return next;
}

// Remove the last logical item without changing the head or initialized
// backing storage. Empty, including capacity zero, is an exact no-op.
#[verified]
#[total]
pub fn drop_back<T,const N:u64>(q:BoundedDeque<T,const N>) -> BoundedDeque<T,const N>
    requires { q.used <= N && ((N == 0 && q.first == 0) || q.first < N) }
    ensures { result.first == old(q).first && result.used <= N }
    ensures { (old(q).used == 0 && result.used == 0) ||
              (old(q).used > 0 && result.used + 1 == old(q).used) }
    ensures { forall k:u64 in 0..N { result.cells[k] == old(q).cells[k] } }
{
    let mut next:BoundedDeque<T,const N> = q;
    if next.used > 0 { next.used = next.used - 1; }
    return next;
}

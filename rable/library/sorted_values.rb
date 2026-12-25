// Bounded sorted multiset over exact concrete integral value types.
// The active prefix is ordered; initialized inactive cells need not be.
pub struct SortedValues<T,const N:u64> { cells:[T;N], used:u64 }
pub struct Insertion<T,const N:u64> {
    cells:[T;N],
    used:u64,
    position:u64,
    accepted:bool
}
pub struct MatchRange { first:u64, past:u64 }

#[verified]
#[total]
pub fn empty<T,const N:u64>(backing:[T;N]) -> SortedValues<T,const N>
    requires { N <= 8 }
    ensures { result.used == 0 }
    ensures { forall k:u64 in 0..N { result.cells[k] == old(backing)[k] } }
{
    return new SortedValues<T,const N> { cells:backing, used:0 };
}

// Return the first active position that is not less than needle, or used.
#[verified]
#[total]
pub fn lower_bound<T,const N:u64>(q:SortedValues<T,const N>, needle:T) -> u64
    requires { N <= 8 && q.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result <= old(q).used }
    ensures { forall k:u64 in 0..N { k >= result || old(q).cells[k] < needle } }
    ensures { forall k:u64 in 0..N { k < result || k >= old(q).used || needle <= old(q).cells[k] } }
{
    let mut lo:u64 = 0;
    let mut hi:u64 = q.used;
    while lo < hi
        invariant { lo <= hi && hi <= q.used }
        invariant { forall k:u64 in 0..N { k >= lo || q.cells[k] < needle } }
        invariant { forall k:u64 in 0..N { k < hi || k >= q.used || needle <= q.cells[k] } }
        decreases { hi - lo }
    {
        let middle:u64 = lo + (hi - lo) / 2;
        if q.cells[middle] < needle { lo = middle + 1; }
        else { hi = middle; }
    }
    return lo;
}

// Return the first active position strictly greater than needle, or used.
#[verified]
#[total]
pub fn upper_bound<T,const N:u64>(q:SortedValues<T,const N>, needle:T) -> u64
    requires { N <= 8 && q.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result <= old(q).used }
    ensures { forall k:u64 in 0..N { k >= result || old(q).cells[k] <= needle } }
    ensures { forall k:u64 in 0..N { k < result || k >= old(q).used || needle < old(q).cells[k] } }
{
    let mut lo:u64 = 0;
    let mut hi:u64 = q.used;
    while lo < hi
        invariant { lo <= hi && hi <= q.used }
        invariant { forall k:u64 in 0..N { k >= lo || q.cells[k] <= needle } }
        invariant { forall k:u64 in 0..N { k < hi || k >= q.used || needle < q.cells[k] } }
        decreases { hi - lo }
    {
        let middle:u64 = lo + (hi - lo) / 2;
        if q.cells[middle] <= needle { lo = middle + 1; }
        else { hi = middle; }
    }
    return lo;
}

// All active matches occupy precisely the half-open interval first..past.
#[verified]
#[total]
pub fn equal_range<T,const N:u64>(q:SortedValues<T,const N>, needle:T) -> MatchRange
    requires { N <= 8 && q.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.first <= result.past && result.past <= old(q).used }
    ensures { forall k:u64 in 0..N { k >= result.first || old(q).cells[k] < needle } }
    ensures { forall k:u64 in 0..N {
        k < result.first || k >= result.past || old(q).cells[k] == needle
    } }
    ensures { forall k:u64 in 0..N {
        k < result.past || k >= old(q).used || needle < old(q).cells[k]
    } }
{
    let first:u64 = lower_bound::<T,const N>(q,needle);
    let past:u64 = upper_bound::<T,const N>(q,needle);
    return new MatchRange { first:first, past:past };
}

// Insert before existing equal values. On full, report the exact lower
// bound but leave every initialized cell of the ordinary value unchanged.
#[verified]
#[total]
pub fn try_insert<T,const N:u64>(q:SortedValues<T,const N>, value:T) -> Insertion<T,const N>
    requires { N <= 8 && q.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.position <= old(q).used }
    ensures { forall k:u64 in 0..N { k >= result.position || old(q).cells[k] < value } }
    ensures { forall k:u64 in 0..N {
        k < result.position || k >= old(q).used || value <= old(q).cells[k]
    } }
    ensures { result.accepted == (old(q).used < N) }
    ensures { (result.accepted && result.used == old(q).used + 1) ||
              (!result.accepted && result.used == old(q).used) }
    ensures { result.used <= N }
    ensures { !result.accepted || result.cells[result.position] == value }
    ensures { forall k:u64 in 0..N {
        (result.accepted && k >= result.position && k <= old(q).used) ||
        result.cells[k] == old(q).cells[k]
    } }
    ensures { forall k:u64 in 0..N {
        !result.accepted || k <= result.position || k > old(q).used ||
        result.cells[k] == old(q).cells[k - 1]
    } }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= result.used || result.cells[i] <= result.cells[j]
    } } }
{
    let position:u64 = lower_bound::<T,const N>(q,value);
    let mut next:SortedValues<T,const N> = q;
    if q.used == N { return new Insertion<T,const N> { cells:next.cells, used:next.used, position:position, accepted:false }; }

    let mut i:u64 = q.used;
    while i > position
        invariant { position <= i && i <= q.used && q.used < N }
        invariant { next.used == q.used }
        invariant { forall k:u64 in 0..N {
            (k > i && k <= q.used) || next.cells[k] == q.cells[k]
        } }
        invariant { forall k:u64 in 0..N {
            k <= i || k > q.used || next.cells[k] == q.cells[k - 1]
        } }
        decreases { i - position }
    {
        next.cells[i] = q.cells[i - 1];
        i = i - 1;
    }
    next.cells[position] = value;
    next.used = q.used + 1;
    return new Insertion<T,const N> { cells:next.cells, used:next.used, position:position, accepted:true };
}

// Convert the flat result to the next ordered collection snapshot.
// This ordinary copy avoids unsupported nested const-generic templates.
#[verified]
#[total]
pub fn into_values<T,const N:u64>(inserted:Insertion<T,const N>) -> SortedValues<T,const N>
    requires { N <= 8 && inserted.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= inserted.used || inserted.cells[i] <= inserted.cells[j]
    } } }
    ensures { result.used == old(inserted).used }
    ensures { forall k:u64 in 0..N { result.cells[k] == old(inserted).cells[k] } }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= result.used || result.cells[i] <= result.cells[j]
    } } }
{
    return new SortedValues<T,const N> { cells:inserted.cells, used:inserted.used };
}
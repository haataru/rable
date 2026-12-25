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
pub struct CountedRange { first:u64, past:u64, count:u64 }
pub struct Removal<T,const N:u64> {
    cells:[T;N],
    used:u64,
    removed:bool,
    previous:T
}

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

// The exact cardinality of an equal range, with its endpoint witnesses.
// Returning the endpoints exposes the same partition proof to callers.
#[verified]
#[total]
pub fn count_matches<T,const N:u64>(q:SortedValues<T,const N>, needle:T) -> CountedRange
    requires { N <= 8 && q.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.first <= result.past && result.past <= old(q).used }
    ensures { result.count == result.past - result.first }
    ensures { forall k:u64 in 0..N { k >= result.first || old(q).cells[k] < needle } }
    ensures { forall k:u64 in 0..N {
        k < result.first || k >= result.past || old(q).cells[k] == needle
    } }
    ensures { forall k:u64 in 0..N {
        k < result.past || k >= old(q).used || needle < old(q).cells[k]
    } }
{
    let range = equal_range::<T,const N>(q,needle);
    return new CountedRange { first:range.first, past:range.past,
                              count:range.past - range.first };
}

// Remove an active index, not a physical backing index. An invalid index
// (including u64::MAX) does not perform arithmetic or touch any cell.
// The returned flag is the discriminant; `absent` is a caller-provided
// initialized value used only when it is false, never a sentinel.
// The old last active cell remains initialized, now inactive; this is
// an ordinary value collection, not a zeroization or resource-release API.
#[verified]
#[total]
pub fn try_remove<T,const N:u64>(q:SortedValues<T,const N>, index:u64, absent:T) -> Removal<T,const N>
    requires { N <= 8 && q.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= q.used || q.cells[i] <= q.cells[j]
    } } }
    ensures { result.removed == (index < old(q).used) }
    ensures { !result.removed || result.previous == old(q).cells[index] }
    ensures { result.removed || result.previous == absent }
    ensures { (index < old(q).used && result.used + 1 == old(q).used) ||
              (index >= old(q).used && result.used == old(q).used) }
    ensures { result.used <= N }
    ensures { forall k:u64 in 0..N {
        (index < old(q).used && k >= index && k < result.used) ||
        result.cells[k] == old(q).cells[k]
    } }
    ensures { forall k:u64 in 0..N {
        index >= old(q).used || k < index || k >= result.used ||
        result.cells[k] == old(q).cells[k + 1]
    } }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= result.used || result.cells[i] <= result.cells[j]
    } } }
{
    let mut next:SortedValues<T,const N> = q;
    if index >= q.used {
        return new Removal<T,const N> { cells:next.cells, used:next.used,
                                        removed:false, previous:absent };
    }
    let previous:T = q.cells[index];
    let last:u64 = q.used - 1;
    let mut i:u64 = index;
    while i < last
        invariant { index <= i && i <= last && last + 1 == q.used }
        invariant { next.used == q.used }
        invariant { forall k:u64 in 0..N {
            (k >= index && k < i) || next.cells[k] == q.cells[k]
        } }
        invariant { forall k:u64 in 0..N {
            k < index || k >= i || next.cells[k] == q.cells[k + 1]
        } }
        decreases { last - i }
    {
        next.cells[i] = q.cells[i + 1];
        i = i + 1;
    }
    next.used = last;
    return new Removal<T,const N> { cells:next.cells, used:next.used,
                                    removed:true, previous:previous };
}

#[verified]
#[total]
pub fn after_remove<T,const N:u64>(removed:Removal<T,const N>) -> SortedValues<T,const N>
    requires { N <= 8 && removed.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= removed.used || removed.cells[i] <= removed.cells[j]
    } } }
    ensures { result.used == old(removed).used }
    ensures { forall k:u64 in 0..N { result.cells[k] == old(removed).cells[k] } }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i > j || j >= result.used || result.cells[i] <= result.cells[j]
    } } }
{
    return new SortedValues<T,const N> { cells:removed.cells, used:removed.used };
}

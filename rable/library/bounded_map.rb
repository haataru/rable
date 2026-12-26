use crate::outcome::Option;

// An ordered, unsorted value map: only the prefix [0,used) is logical storage.
// Keys are unique within that prefix, and values may be any admitted Copy scalar.
// Backing cells outside the prefix are initialized but have no map meaning.
pub struct BoundedMap<T,const N:u64> { keys:[u64;N], values:[T;N], used:u64 }
pub struct Put<T,const N:u64> { state:BoundedMap<T,const N>, accepted:bool, inserted:bool }

#[verified]
#[total]
pub fn empty<T,const N:u64>(keys:[u64;N], values:[T;N]) -> BoundedMap<T,const N>
    requires { N <= 8 }
    ensures { result.used == 0 }
    ensures { forall k:u64 in 0..N { result.keys[k] == keys[k] && result.values[k] == values[k] } }
{
    return new BoundedMap<T,const N>{keys,values,used:0};
}

// Used is the not-found sentinel, not a key or value sentinel.
#[verified]
#[total]
pub fn find<T,const N:u64>(m:BoundedMap<T,const N>, key:u64) -> u64
    requires { N <= 8 && m.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= m.used || m.keys[i] != m.keys[j]
    } } }
    ensures { result <= m.used }
    ensures { result == m.used || m.keys[result] == key }
    ensures { forall k:u64 in 0..N { k >= m.used || k == result || m.keys[k] != key } }
{
    let mut i:u64 = 0;
    while i < m.used
        invariant { i <= m.used }
        invariant { forall k:u64 in 0..N { k >= i || m.keys[k] != key } }
        decreases { m.used-i }
    {
        if m.keys[i] == key { return i; }
        i = i+1;
    }
    return i;
}

#[verified]
#[total]
pub fn get<T,const N:u64>(m:BoundedMap<T,const N>, key:u64) -> Option<T>
    requires { N <= 8 && m.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= m.used || m.keys[i] != m.keys[j]
    } } }
    ensures { is_variant(result,Option::<T>::Some) ==
        (exists k:u64 in 0..N { k < m.used && m.keys[k] == key }) }
    ensures { forall k:u64 in 0..N {
        k >= m.used || m.keys[k] != key ||
        (is_variant(result,Option::<T>::Some) && payload(result,Option::<T>::Some,0) == m.values[k])
    } }
{
    let i = find::<T,const N>(m,key);
    if i == m.used { return Option::<T>::None; }
    return Option::<T>::Some(m.values[i]);
}

// A full map can replace an existing value; only a new key needs free capacity.
// Failed insertion and unrelated cells are exact value-preserving transitions.
#[verified]
#[total]
pub fn put<T,const N:u64>(m:BoundedMap<T,const N>, key:u64, value:T) -> Put<T,const N>
    requires { N <= 8 && m.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= m.used || m.keys[i] != m.keys[j]
    } } }
    ensures { result.accepted ==
        (m.used < N || (exists k:u64 in 0..N { k < m.used && m.keys[k] == key })) }
    ensures { result.inserted ==
        (m.used < N && (forall k:u64 in 0..N { k >= m.used || m.keys[k] != key })) }
    ensures { result.state.used <= N }
    ensures { result.inserted || result.state.used == m.used }
    ensures { !result.inserted || result.state.used == m.used+1 }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= result.state.used || result.state.keys[i] != result.state.keys[j]
    } } }
    ensures { forall k:u64 in 0..N {
        (result.inserted && k == m.used) || result.state.keys[k] == m.keys[k]
    } }
    ensures { forall k:u64 in 0..N {
        (result.accepted && ((k < m.used && m.keys[k] == key) || (result.inserted && k == m.used))) ||
        result.state.values[k] == m.values[k]
    } }
    ensures { !result.inserted || result.state.keys[m.used] == key }
    ensures { !result.accepted ||
        (exists k:u64 in 0..N {
            k < result.state.used && result.state.keys[k] == key && result.state.values[k] == value
        }) }
{
    let i = find::<T,const N>(m,key);
    let mut next = m;
    if i < m.used {
        next.values[i] = value;
        return new Put<T,const N>{state:next,accepted:true,inserted:false};
    }
    if m.used == N { return new Put<T,const N>{state:next,accepted:false,inserted:false}; }
    next.keys[i] = key;
    next.values[i] = value;
    next.used = m.used+1;
    return new Put<T,const N>{state:next,accepted:true,inserted:true};
}

// Stable compaction over one initialized value array. Reusing the same exact
// frame contract for keys and values keeps the paired transition compositional.
#[verified]
#[total]
fn compact<T,const N:u64>(src:[T;N], pos:u64, end:u64) -> [T;N]
    requires { N <= 8 && pos <= end && end <= N }
    ensures { forall k:u64 in 0..N { (k >= pos && k+1 < end) || result[k] == src[k] } }
    ensures { forall k:u64 in 0..N { k < pos || k+1 >= end || result[k] == src[k+1] } }
{
    let mut next = src;
    if pos == end { return next; }
    let last:u64 = end-1;
    let mut i:u64 = pos;
    while i < last
        invariant { pos <= i && i <= last && last < N }
        invariant { forall k:u64 in 0..N { (k >= pos && k < i) || next[k] == src[k] } }
        invariant { forall k:u64 in 0..N { k < pos || k >= i || next[k] == src[k+1] } }
        decreases { last-i }
    {
        next[i] = src[i+1];
        i = i+1;
    }
    return next;
}
// Stable removal compacts only the active suffix; unused storage is not
// zeroized. The previous value is meaningful exactly when removed is true.
pub struct Removal<T,const N:u64> {
    state:BoundedMap<T,const N>, removed:bool, position:u64, previous:T
}

#[verified]
#[total]
pub fn remove<T,const N:u64>(m:BoundedMap<T,const N>, key:u64, absent:T) -> Removal<T,const N>
    requires { N <= 8 && m.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= m.used || m.keys[i] != m.keys[j]
    } } }
    ensures { result.position <= m.used && result.removed == (result.position < m.used) }
    ensures { result.removed == (exists k:u64 in 0..N { k < m.used && m.keys[k] == key }) }
    ensures { !result.removed ||
        (m.keys[result.position] == key && result.previous == m.values[result.position]) }
    ensures { result.removed || result.previous == absent }
    ensures { result.state.used <= N }
    ensures { result.removed || result.state.used == m.used }
    ensures { !result.removed || result.state.used+1 == m.used }
    ensures { forall k:u64 in 0..N {
        (result.removed && k >= result.position && k < result.state.used) ||
        (result.state.keys[k] == m.keys[k] && result.state.values[k] == m.values[k])
    } }
    ensures { forall k:u64 in 0..N {
        !result.removed || k < result.position || k >= result.state.used ||
        (result.state.keys[k] == m.keys[k+1] && result.state.values[k] == m.values[k+1])
    } }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= result.state.used || result.state.keys[i] != result.state.keys[j]
    } } }
    ensures { forall k:u64 in 0..N { k >= result.state.used || result.state.keys[k] != key } }
{
    let pos = find::<T,const N>(m,key);
    let mut next = m;
    if pos == m.used {
        return new Removal<T,const N>{state:next,removed:false,position:pos,previous:absent};
    }
    let previous:T = m.values[pos];
    let last:u64 = m.used-1;
    next.keys = compact::<u64,const N>(m.keys,pos,m.used);
    next.values = compact::<T,const N>(m.values,pos,m.used);
    next.used = last;
    return new Removal<T,const N>{state:next,removed:true,position:pos,previous};
}

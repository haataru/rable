pub struct BoundedVec<T,const N:u64> { cells:[T;N], used:u64 }

#[verified]
#[total]
pub fn try_push<T,const N:u64>(v:BoundedVec<T,const N>, item:T) -> BoundedVec<T,const N>
    requires { v.used <= N }
    ensures {
        (old(v).used == N && result.used == old(v).used) ||
        (old(v).used < N && result.used == old(v).used + 1)
    }
    ensures { old(v).used == N || result.cells[old(v).used] == item }
    ensures { forall k:u64 in 0..N {
        (old(v).used < N && k == old(v).used) || result.cells[k] == old(v).cells[k]
    } }
{
    let mut next:BoundedVec<T,const N> = v;
    if next.used == N { return next; }
    next.cells[next.used] = item;
    next.used = next.used + 1;
    return next;
}

#[verified]
#[total]
pub fn peek<T,const N:u64>(v:BoundedVec<T,const N>, index:u64) -> T
    requires { index < v.used && v.used <= N }
    ensures { result == old(v).cells[index] }
{
    return v.cells[index];
}

#[verified]
#[total]
pub fn drop_last<T,const N:u64>(v:BoundedVec<T,const N>) -> BoundedVec<T,const N>
    requires {v.used <= N}
    ensures {
        (old(v).used == 0 && result.used == 0) ||
        (old(v).used > 0 && result.used + 1 == old(v).used)
    }
    ensures { forall k:u64 in 0..N {result.cells[k] == old(v).cells[k]} }
{
    let mut next:BoundedVec<T,const N> = v;
    if next.used > 0 { next.used = next.used - 1; }
    return next;
}

#[verified]
#[total]
pub fn append_one<T,const M:u64>(v:BoundedVec<T,const M>, item:T) -> BoundedVec<T,const M>
    requires { v.used <= M }
    ensures {
        (old(v).used == M && result.used == old(v).used) ||
        (old(v).used < M && result.used == old(v).used + 1)
    }
    ensures { old(v).used == M || result.cells[old(v).used] == item }
    ensures { forall k:u64 in 0..M {
        (old(v).used < M && k == old(v).used) || result.cells[k] == old(v).cells[k]
    } }
{
    return try_push::<T,const M>(v,item);
}

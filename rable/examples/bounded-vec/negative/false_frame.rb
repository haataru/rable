struct BoundedVec<T,const N:u64>{cells:[T;N],used:u64}
#[total] #[verified]
fn broken<T,const N:u64>(v:BoundedVec<T,const N>,x:T)->BoundedVec<T,const N>
    requires {v.used < N}
    ensures {forall k:u64 in 0..N {result.cells[k]==old(v).cells[k]}}
{
    let mut changed=v;
    changed.cells[changed.used]=x;
    return changed;
}
fn main()->u64{
    let v=new BoundedVec<u16,const 2>{cells:[0,0],used:0};
    let c=broken::<u16,const 2>(v,3);
    return c.used;
}

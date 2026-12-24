struct Buffer<T,const N:u64> { data:[T;N], used:bool }
const NIL:u64=0;

#[verified]
#[total]
fn empty(x:Buffer<i8,const NIL>) -> Buffer<i8,const 0>
    ensures { result.used == old(x).used && result.data.len() == 0 }
{
    return x;
}

#[verified]
#[total]
fn main() -> bool
    ensures { result }
{
    let b:Buffer<i8,const NIL> = new Buffer<i8,const 0> { data:[], used:true };
    return empty(b).used;
}

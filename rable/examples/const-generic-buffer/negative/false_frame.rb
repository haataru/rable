struct Buffer<T,const N:u64>{data:[T;N],count:u64}
#[total]
fn wrong(x:Buffer<u16,const 2>)->Buffer<u16,const 2>
    requires { x.data[1] == 7 }
    ensures { result.data[1] == old(x).data[1] }
{
    let mut next:Buffer<u16,const 2> = x;
    next.data[1] = 8;
    return next;
}

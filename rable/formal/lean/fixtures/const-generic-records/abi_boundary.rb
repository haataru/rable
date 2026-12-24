struct Buffer<const N:u64>{data:[u64;N]}
#[verified] #[total]
fn read(x:Buffer<const 32>)->u64 ensures {result==x.data[31]} {return x.data[31];}
#[verified] #[total]
fn copy(x:Buffer<const 31>)->Buffer<const 31>
    ensures {result.data[30]==old(x).data[30]}
{return x;}
#[verified]
fn main()->u64 ensures {result==42} {
    let large:Buffer<const 32> = new Buffer<const 32>{data:[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42]};
    let ret:Buffer<const 31> = copy(new Buffer<const 31>{data:[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42]});
    assert(read(large)==42);
    return ret.data[30];
}

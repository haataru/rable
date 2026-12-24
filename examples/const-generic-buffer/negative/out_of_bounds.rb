struct Buffer<T,const N:u64>{data:[T;N],count:u64}
#[total]
fn wrong(x:Buffer<i16,const 2>,i:u64)->i16
    requires { i == 2 }
{
    return x.data[i];
}

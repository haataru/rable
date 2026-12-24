struct Buffer<T,const N:u64>{data:[T;N],live:bool}
#[total]
fn wrong(x:Buffer<u8,const 2>)->Buffer<u8,const 4>{return x;}

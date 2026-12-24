struct Buffer<T,const N:u64>{data:[T;N],head:u64,count:u64}
fn wrong(x:Buffer<u8,const 32>){}

struct Buffer<T,const N:u64>{data:[T;N]}
fn wrong(x:Buffer<u8,const 33>){}

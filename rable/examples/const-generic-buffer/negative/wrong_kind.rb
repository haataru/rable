const CAP:u64=4;
struct Buffer<T,const N:u64>{data:[T;N],live:bool}
fn wrong(x:Buffer<u8,CAP>){}

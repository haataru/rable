struct Buffer<const N:u64>{data:[u64;N],flag:bool}
#[verified]
fn bad(x:Buffer<const 2>,i:u64)->u64 requires {i==2} {return x.data[i];}
fn main()->u64{return 0;}

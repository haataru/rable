struct Buffer<const N:u64>{data:[u64;N]}
#[total] fn invalid(x:Buffer<const 32>)->Buffer<const 32>{return x;}
fn main()->u64{return 0;}

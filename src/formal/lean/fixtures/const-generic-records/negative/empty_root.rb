struct Buffer<const N:u64>{data:[u64;N]}
fn invalid(x:Buffer<const 0>){}
fn main()->u64{return 0;}

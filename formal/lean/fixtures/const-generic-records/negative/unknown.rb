struct Buffer<const N:u64>{data:[u64;N],flag:bool}
fn invalid(x:Buffer<const Missing>){}
fn main()->u64{return 0;}

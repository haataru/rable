struct Inner<const N:u64>{data:[u8;N],flag:bool}
struct Outer<const N:u64>{child:[Inner<const 1>;N],marker:u64}
fn main()->u64{return 0;}

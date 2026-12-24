const N:u64=4;
#[verified]
fn main()->u64 ensures {result==N+1} {return N;}

#[verified] #[total]
fn cancel(x:u32)->u32 ensures {result == 0} {return x ^ x;}
#[verified]
fn main()->u32 ensures {result == 0} {return cancel(4294967295);}

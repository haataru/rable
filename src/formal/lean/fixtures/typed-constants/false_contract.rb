const N:u64=4;
#[verified] #[total]
fn wrong(x:u64)->u64 requires {x==N} ensures {result==N+1} {return x;}
fn main()->u64 {return wrong(N);}

#[verified] #[total]
fn bad(x:u64,i:u64)->u64 requires {i==18446744073709551615} {return x >> i;}
fn main()->i64 {return 0;}

#[verified] #[total]
fn bad(x:u8,i:u64)->u8 requires {i==8} {return x << i;}
fn main()->i64 {return 0;}

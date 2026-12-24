#[verified] #[total]
fn bad(x:u8)->u8 requires {x==255} {return x+x;}
fn main()->i64 {return 0;}

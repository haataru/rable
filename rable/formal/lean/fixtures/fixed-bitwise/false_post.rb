#[verified] #[total]
fn bad(x:u8)->u8 requires {x==1} ensures {result==3} {return x << 1;}
fn main()->i64 {return 0;}

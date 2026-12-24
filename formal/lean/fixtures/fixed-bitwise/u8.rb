#[verified] #[total]
fn truncating(x:u8)->u8 requires {x == 255} ensures {result == 254} {return x << 1;}
#[verified]
fn main()->u8 ensures {result == 254} {return truncating(255);}

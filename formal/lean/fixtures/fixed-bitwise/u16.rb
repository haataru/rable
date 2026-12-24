#[verified] #[total]
fn logical(x:u16)->u16 requires {x == 32768} ensures {result == 1} {return x >> 15;}
#[verified]
fn main()->u16 ensures {result == 1} {return logical(32768);}

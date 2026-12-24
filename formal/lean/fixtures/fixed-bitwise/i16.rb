#[verified] #[total]
fn arithmetic(x:i16)->i16 requires {x == -32768} ensures {result == -1} {return x >> 15;}
#[verified]
fn main()->i16 ensures {result == -1} {return arithmetic(-32768);}

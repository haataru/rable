#[verified] #[total]
fn arithmetic(x:i8)->i8 requires {x == -128} ensures {result == -1} {return x >> 7;}
#[verified]
fn main()->i8 ensures {result == -1} {return arithmetic(-128);}

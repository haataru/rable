#[verified] #[total]
fn left(x:i32)->i32 requires {x == 1073741824} ensures {result == -2147483648} {return x << 1;}
#[verified]
fn main()->i32 ensures {result == -2147483648} {return left(1073741824);}

#[verified] #[total]
fn twice(x:i64)->i64 requires {x>=0 && x<=21} ensures {result==old(x)*2} {return x+x;}
#[verified]
fn main()->i64 ensures {result==42} {return twice(21);}

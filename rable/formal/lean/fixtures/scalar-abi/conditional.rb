#[verified] #[total] fn selected(x:i64)->i64 requires {x>=0} ensures {result==old(x)} {return x;}

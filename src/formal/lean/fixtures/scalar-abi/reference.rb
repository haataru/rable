#[verified] #[total] fn selected(r:&[i64;2])->i64 ensures {result==old(*r)[0]} {return (*r)[0];}

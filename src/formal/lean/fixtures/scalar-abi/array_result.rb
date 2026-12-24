#[verified] #[total] fn selected(x:i64)->[i64;2] ensures {result[0]==old(x)} {return [x,0];}

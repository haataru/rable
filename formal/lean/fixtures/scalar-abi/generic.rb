#[verified] #[total] fn selected<T>(x:T)->T ensures {result==old(x)} {return x;}

#[total] fn internal_use()->i64 {return selected::<i64>(1);}

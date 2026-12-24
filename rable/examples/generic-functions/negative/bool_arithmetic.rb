#[total] fn bump<T>(x:T)->T { return x + 1; }
fn main()->bool { return bump::<bool>(true); }

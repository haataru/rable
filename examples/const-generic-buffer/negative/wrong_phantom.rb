struct Marker<const N:u64>{live:bool}
#[total]
fn wrong(x:Marker<const 2>)->Marker<const 4>{return x;}

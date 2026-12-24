pub const N:u64=2;
pub struct Slot<T>{value:T,occupied:bool}
pub struct Table{cells:[Slot<u64>;N],tag:u64}
pub enum Response{Retry,Ready(Table),Batch([Slot<u64>;N]),Zero([u8;0])}

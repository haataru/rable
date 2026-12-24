pub const CAP:u64=2;
pub struct Slot{occupied:bool,generation:u8,payload:u16}
pub struct Table{marker:u64,slots:[Slot;CAP],accepted:bool}

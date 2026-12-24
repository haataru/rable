use crate::format::Reading;
pub const CAP:u64 = 2;
pub const MAX_GEN:u16 = 65535;

// Decoded records are stored, not raw pointers or persistent bytes.
pub struct Slot { live:bool, initialized:bool, generation:u16, record:Reading }
pub struct Handle { journal_id:u16, index:u64, generation:u16 }
pub struct Journal { identity:u16, slots:[Slot;CAP] }
pub struct AppendOutcome { state:Journal, handle:Handle, accepted:bool, format_valid:bool, available:bool }
pub struct InvalidateOutcome { state:Journal, accepted:bool }

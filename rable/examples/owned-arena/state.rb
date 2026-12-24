use crate::config::CAP;

// A handle is an ordinary owned value, never a pointer.
pub struct Handle { arena_id:u16, index:u64, generation:u16 }
pub struct Slot { live:bool, initialized:bool, generation:u16, value:u16 }
pub struct Arena<const N:u64> { identity:u16, slots:[Slot;N] }
pub struct Mutation { state:Arena<const CAP>, accepted:bool }

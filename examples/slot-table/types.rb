use crate::config::CAPACITY as CAP;

pub struct Slot { occupied: bool, generation: u16, value: u16 }
pub struct Handle { index: u64, generation: u16 }
pub struct Table { slots: [Slot; CAP], tag: u16 }
pub struct Allocation { state: Table, handle: Handle, accepted: bool }
pub struct Release { state: Table, released: bool }
pub struct Lookup { value: u16, present: bool }
pub struct Filled { state: Table, first: Handle }

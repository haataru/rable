use crate::config::CAP;
pub struct Slot { occupied: bool, generation: u16, value: u16 }
pub struct Handle { index: u64, generation: u16 }
pub struct Table { slots: [Slot; CAP], tag: u16 }

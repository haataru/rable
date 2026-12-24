use crate::config::CAPACITY as CAP;

pub struct Cells { data: [u16; CAP] }
pub struct Cursor { head: u64, count: u64 }
pub struct Queue { storage: Cells, cursor: Cursor }
pub struct Push { state: Queue, accepted: bool }
pub struct Pop { state: Queue, value: u16, present: bool }

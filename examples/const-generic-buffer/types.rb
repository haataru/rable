use crate::config::CAP;
pub struct Buffer<T,const N:u64> { data: [T;N], head: u64, count: u64 }
pub struct Push4 { state: Buffer<u16,const CAP>, accepted: bool }
pub struct Pop4 { state: Buffer<u16,const CAP>, value: u16, present: bool }

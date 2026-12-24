// Fixed seven-byte storage record, not a network protocol.
// Version 1, payload length 3, big-endian reading, flags 0..7,
// then little-endian additive checksum of the first five octets.
pub const VERSION:u8 = 1;
pub const PAYLOAD_LEN:u8 = 3;
pub const LEN:u64 = 7;
pub const ENVELOPE:u64 = 9;
pub struct Reading { value:u16, flags:u8 }
pub enum Result<T,E> { Ok(T), Err(E) }

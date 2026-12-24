// Expose a single capacity declaration and derive related bounds and masks.
// Forward references are ordinary deterministic compile-time dependencies.
pub const CAPACITY: u64 = BASE + 1;
pub const LAST_INDEX: u64 = CAPACITY - 1;
pub const STATUS_MASK: u8 = (1 << VALID_SHIFT) | DIRTY;
pub const RESERVED_MASK: u8 = ~STATUS_MASK;
pub const ENABLED: bool = CAPACITY == 4 && STATUS_MASK == 96 && RESERVED_MASK == 159;

const BASE: u64 = 3;
const VALID_SHIFT: u64 = 6;
const DIRTY: u8 = 32;

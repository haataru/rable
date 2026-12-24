use crate::config::CAPACITY as CAP;
use crate::config::STATUS_MASK as STATUS;
use crate::config::RESERVED_MASK;
use crate::config::ENABLED;

#[verified]
#[total]
pub fn header() -> u8
    ensures { result == 96 }
{
    return STATUS;
}

#[verified]
#[total]
pub fn complement() -> u8
    ensures { result == 159 }
{
    return RESERVED_MASK;
}

#[verified]
#[total]
pub fn enabled() -> bool
    ensures { result }
{
    return ENABLED;
}

// The parameter shadows CAP in ordinary expressions; the array extent is
// resolved in the constant namespace. The later local initializer sees the
// parameter until the new binding is installed.
#[verified]
#[total]
pub fn shadowed(CAP: u64) -> u64
    requires { CAP <= 10 }
    ensures { result == old(CAP) + 5 }
{
    let words: [u16; CAP] = [1, 2, 3, 4];
    let CAP: u64 = CAP + 1;
    return CAP + words.len();
}

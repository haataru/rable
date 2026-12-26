// Forward distance between readings of a free-running full-width unsigned counter.
use crate::counter::ticks_since;

// Closed set of register widths; a signed reading cannot silently choose a period.
pub trait CounterWord {
    fn maximum(self:Self) -> u64;
}

impl CounterWord for u8 {
    #[verified]
    #[total]
    fn maximum(self:u8) -> u64
        ensures { result == 255 }
    {
        return 255;
    }
}

impl CounterWord for u16 {
    #[verified]
    #[total]
    fn maximum(self:u16) -> u64
        ensures { result == 65535 }
    {
        return 65535;
    }
}

impl CounterWord for u32 {
    #[verified]
    #[total]
    fn maximum(self:u32) -> u64
        ensures { result == 4294967295 }
    {
        return 4294967295;
    }
}

impl CounterWord for u64 {
    #[verified]
    #[total]
    fn maximum(self:u64) -> u64
        ensures { result == 18446744073709551615 }
    {
        return 18446744073709551615;
    }
}

#[verified]
#[total]
pub fn elapsed<T:CounterWord>(previous:T, current:T) -> u64
    ensures { previous > current ||
              result == cast::<u64>(current) - cast::<u64>(previous) }
    ensures { previous <= current ||
              result == cast::<u64>(~cast::<T>(0)) - cast::<u64>(previous) + cast::<u64>(current) + 1 }
{
    let last = <T as CounterWord>::maximum(previous);
    return ticks_since(cast::<u64>(previous),cast::<u64>(current),last);
}

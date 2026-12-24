mod format;
mod codec;
mod journal_state;
mod journal;
mod journal_consumer;
use crate::format::Reading;
use crate::journal_consumer::exercise as observe_journal;
use crate::journal_consumer::separate;

#[verified]
#[total]
fn exercise(value:u16,flags:u8)->u64
    ensures { flags <= 7 || result == 18446744073709551615 }
    ensures { flags > 7 || result == cast::<u64>(value)*256 + cast::<u64>(flags) }
{
    if flags > 7 { return 18446744073709551615; }
    assert(separate());
    return observe_journal(new Reading { value:value,flags:flags });
}

#[verified]
#[total]
fn main()->u64
    ensures { result == 1192965 }
{
    return exercise(4660,5);
}

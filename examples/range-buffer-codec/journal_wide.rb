mod format;
mod codec;
mod journal_state;
mod journal;
mod journal_consumer;
use crate::format::Reading;
use crate::journal_consumer::exercise;

#[verified]
#[total]
fn main()->u64
    ensures { result == 16776967 }
{
    return exercise(new Reading { value:65535,flags:7 });
}

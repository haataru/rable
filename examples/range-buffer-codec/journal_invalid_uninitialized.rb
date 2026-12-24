mod format;
mod codec;
mod journal_state;
mod journal;
use crate::format::Reading;
use crate::format::Result;
use crate::journal_state::Journal;
use crate::journal_state::Handle;
use crate::journal::read;

#[verified]
#[total]
fn wrong(j:Journal,h:Handle)->bool
    requires { h.journal_id == j.identity && h.index == 0 && h.generation == j.slots[0].generation &&
        j.slots[0].live && !j.slots[0].initialized }
    ensures { result }
{
    return is_variant(read(j,h),Result::<Reading,bool>::Ok);
}

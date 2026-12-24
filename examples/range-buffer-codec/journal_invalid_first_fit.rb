mod format;
mod codec;
mod journal_state;
mod journal;
use crate::format::LEN;
use crate::journal_state::Journal;
use crate::journal_state::AppendOutcome;
use crate::journal::append;

#[verified]
#[total]
fn wrong(j:Journal)->AppendOutcome
    requires { !j.slots[0].live && j.slots[0].generation == 0 &&
               !j.slots[1].live && j.slots[1].generation == 0 }
    ensures { result.handle.index == 1 }
{
    let bytes:[u8;LEN] = [1,3,0,42,1,47,0];
    return append(j,&bytes[0..LEN]);
}

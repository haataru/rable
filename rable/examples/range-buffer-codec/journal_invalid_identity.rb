mod format;
mod codec;
mod journal_state;
mod journal;
use crate::journal_state::Journal;
use crate::journal_state::Handle;
use crate::journal_state::InvalidateOutcome;
use crate::journal::invalidate;

#[verified]
#[total]
fn wrong(j:Journal,h:Handle)->InvalidateOutcome
    requires { j.identity == 7 && h.journal_id == 8 && h.index == 0 &&
        h.generation == j.slots[0].generation && j.slots[0].live }
    ensures { result.accepted }
{
    return invalidate(j,h);
}

mod config;
mod variants;
mod state;
mod operations;
use crate::config::CAP;
use crate::state::Arena;
use crate::state::Handle;
use crate::state::Mutation;
use crate::operations::write;

#[verified]
#[total]
fn wrong(a:Arena<const CAP>, h:Handle) -> bool
    requires { a.identity == 3 && h.arena_id == 4 && h.index == 0 &&
        a.slots[0].live && a.slots[0].initialized && a.slots[0].generation == h.generation }
    ensures { result }
{
    let attempt:Mutation = write(a,h,42);
    return attempt.accepted;
}

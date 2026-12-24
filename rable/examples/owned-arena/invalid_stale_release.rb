mod config;
mod variants;
mod state;
mod operations;
use crate::config::CAP;
use crate::state::Arena;
use crate::state::Handle;
use crate::state::Mutation;
use crate::operations::release;

#[verified]
#[total]
fn wrong(a:Arena<const CAP>, h:Handle) -> bool
    requires { h.arena_id == a.identity && h.index == 0 &&
        a.slots[0].live && a.slots[0].generation == 2 && h.generation == 1 }
    ensures { result }
{
    let attempt:Mutation = release(a,h);
    return attempt.accepted;
}

mod config;
mod variants;
mod state;
mod operations;
use crate::config::CAP;
use crate::state::Arena;
use crate::state::Handle;
use crate::variants::Option;
use crate::operations::read;

#[verified]
#[total]
fn wrong(a:Arena<const CAP>, h:Handle) -> bool
    requires { a.identity == 7 && h.arena_id == a.identity && h.index == 0 &&
        a.slots[0].live && !a.slots[0].initialized && a.slots[0].generation == h.generation }
    ensures { result }
{
    let value:Option<u16> = read(a,h);
    return is_variant(value,Option::<u16>::Some);
}

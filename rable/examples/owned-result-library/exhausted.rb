mod config;
mod variants;
mod state;
mod operations;
use crate::state::Slot;
use crate::state::Table;
use crate::state::Handle;
use crate::variants::Result;
use crate::variants::Option;
use crate::operations::allocate;
use crate::operations::lookup;

#[verified]
#[total]
fn main() -> u16
    ensures { result == 65535 }
{
    let cell: Slot = new Slot { occupied: false, generation: 65535, value: 0 };
    let table: Table = new Table { slots: [cell,cell], tag: 17 };
    let rejected: Result<Handle,bool> = allocate(table);
    assert(is_variant(rejected,Result::<Handle,bool>::Err));
    let invalid: Handle = new Handle { index: 2, generation: 0 };
    let absent: Option<Slot> = lookup(table,invalid);
    assert(is_variant(absent,Option::<Slot>::None));
    match rejected {
        Result::<Handle,bool>::Ok(handle) => { return 0; },
        Result::<Handle,bool>::Err(flag) => {
            if flag { return 65535; }
            return 0;
        },
    }
}

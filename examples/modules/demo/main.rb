mod memory;
mod state;
mod left;
mod right;

use crate::memory::Cell;
use crate::memory::make as pack;
use crate::state::Status;
use crate::state::ready;
use crate::left::value as left_value;
use crate::right::value as right_value;

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    let cell: Cell<i64> = pack::<i64>(left_value() + right_value());
    let status: Status = ready(cell.value);
    match status {
        Status::Idle => { return 0; },
        Status::Ready(v) => { return v; },
    }
}

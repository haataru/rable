mod types;
mod queue;
use crate::types::Queue;
use crate::types::Cells;
use crate::types::Cursor;
use crate::types::Pop;
use crate::queue::dequeue;
#[verified]
fn main() -> i64 {
    let bad: Queue = new Queue { storage: new Cells { data: [1, 2, 3, 4] }, cursor: new Cursor { head: 0, count: 5 } };
    let result_value: Pop = dequeue(bad);
    return 0;
}

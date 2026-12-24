mod types;
mod queue;
use crate::types::Queue;
use crate::types::Cells;
use crate::types::Cursor;
use crate::types::Push;
use crate::queue::enqueue;
#[verified]
fn main() -> i64 {
    let bad: Queue = new Queue { storage: new Cells { data: [1, 2, 3, 4] }, cursor: new Cursor { head: 4, count: 0 } };
    let result_value: Push = enqueue(bad, 5);
    return 0;
}

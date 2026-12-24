mod state;
mod operations;
use crate::state::Cursor;
use crate::state::State;
use crate::operations::advance;

#[verified]
fn main()->i64 ensures {result==20} {
    let original:State = new State{stamp:7,cursor:new Cursor{head:1,limit:10}};
    let first=advance(original);
    let second=advance(first);
    assert(original.cursor.head==1 && first.cursor.head==2);
    return second.stamp+cast::<i64>(second.cursor.head)+cast::<i64>(second.cursor.limit);
}

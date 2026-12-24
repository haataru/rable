mod outer;
use crate::outer::inner::Box as Container;
use crate::outer::inner::pack as make_box;
use crate::outer::inner::State as Status;
use crate::outer::inner::ready;

#[verified]
fn main()->i64 ensures { result==42 } {
    let value:Container<i64> = make_box::<i64>(42);
    let status:Status = ready();
    match status {
        Status::Ready => { return value.value; },
        Status::Waiting => { return 0; },
    }
}

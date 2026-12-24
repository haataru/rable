mod types;
mod helpers;
use crate::types::Page;
use crate::types::Point as Coord;
use crate::types::generic::Box as Cell;
use crate::helpers::identity as copy;
use crate::helpers::child as get_child;

#[verified] #[total]
fn boot()->i64 ensures {result == 53} {
    let original:Page = new Page{
        length:11,
        tag:new Cell<u16>{value:30},
        point:new Coord{x:5,y:7},
    };
    let saved:Page = copy(original);
    let p:Coord = get_child(saved);
    assert(original.point.x == 5 && saved.tag.value == 30);
    return p.x + p.y + cast::<i64>(saved.tag.value) + saved.length;
}

#[verified]
fn main()->i64 ensures {result == 53} { return boot(); }

// A closed external entry is not itself an internal source call target.
#[verified] #[total]
fn object_entry()->i64 ensures {result == 53} { return boot(); }

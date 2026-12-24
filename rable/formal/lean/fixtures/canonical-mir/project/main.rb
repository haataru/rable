mod types;
mod operations;
use crate::types::Box as Tag;
use crate::types::Segment;
use crate::types::Page;
use crate::operations::update;

#[verified]
fn main()->u16 ensures {result==9} {
    let source:Page=new Page{cells:new Segment{data:[1,3]},tag:new Tag<u16>{value:10}};
    let changed=update(source,1);
    return changed.cells.data[1];
}

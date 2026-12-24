mod types;
mod operations;
use crate::types::Slot as Entry;
use crate::types::Table;
use crate::types::Response as Reply;
use crate::operations::ready;
use crate::operations::batch;

#[verified]
fn main()->u64 ensures {result==42} {
    let a=new Entry<u64>{value:11,occupied:true};
    let b=new Entry<u64>{value:31,occupied:true};
    let mut table:Table=new Table{cells:[a,b],tag:8};
    let response:Reply=ready(table);
    table.cells[1]=new Entry<u64>{value:0,occupied:false};
    let copied:Reply=Reply::Batch([a,b]);
    let first=batch(copied);
    match response {
        Reply::Retry=>{return 0;},
        Reply::Ready(snapshot)=>{assert(snapshot.tag==8);return snapshot.cells[1].value+first;},
        Reply::Batch(items)=>{return items[0].value;},
        Reply::Zero(empty)=>{return empty.len();},
    }
}

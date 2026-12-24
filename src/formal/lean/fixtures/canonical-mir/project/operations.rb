use crate::types::Page;
#[verified] #[total]
pub fn update(p:Page,i:u64)->Page
    requires {i<2}
    ensures {result.cells.data[i]==(old(p).cells.data[i] ^ old(p).tag.value)}
    ensures {result.tag.value==old(p).tag.value}
    ensures {forall j:u64 in 0..2 {j==i || result.cells.data[j]==old(p).cells.data[j]}}
{
    let mut next:Page=p;
    next.cells.data[i]=next.cells.data[i] ^ next.tag.value;
    return next;
}

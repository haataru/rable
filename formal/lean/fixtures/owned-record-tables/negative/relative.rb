struct Slot{left:u64,right:u64}
struct Table{head:u64,slots:[Slot;1],tail:u64}
#[verified] fn read(t:Table,i:u64)->u64
    requires {i==1}
{ return t.slots[i].left; }
fn main()->u64 {return 0;}

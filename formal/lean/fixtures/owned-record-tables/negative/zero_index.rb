struct Slot{value:u64}
struct Table{first:u64,slots:[Slot;0],last:u64}
#[verified] fn bad(t:Table)->u64 {return t.slots[0].value;}
fn main()->u64 {return 0;}

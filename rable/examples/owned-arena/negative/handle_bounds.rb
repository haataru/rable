struct Slot { value:u16 }
struct Arena<const N:u64>{ identity:u16, slots:[Slot;N] }
struct Handle { arena_id:u16,index:u64,generation:u16 }
#[total]
fn wrong(a:Arena<const 2>,h:Handle)->u16
    requires { h.index == 2 }
{
    return a.slots[h.index].value;
}

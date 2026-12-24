struct Slot { live:bool, initialized:bool, generation:u16, value:u16 }
struct Arena<const N:u64>{ identity:u16, slots:[Slot;N] }
#[total]
fn wrong(a:Arena<const 2>)->Arena<const 2>
    requires { a.slots[1].initialized }
    ensures { result.slots[1].initialized == old(a).slots[1].initialized }
{
    let mut next:Arena<const 2> = a;
    let previous:Slot = a.slots[1];
    next.slots[1] = new Slot { live:previous.live,initialized:false,generation:previous.generation,value:previous.value };
    return next;
}

struct Slot{value:u64,flag:bool}
enum Reply{Ready([Slot;2]),Empty}
#[verified]
fn read(r:Reply)->u64
    requires {is_variant(r,Reply::Ready) && payload(r,Reply::Ready,0)[0].value==42 && payload(r,Reply::Ready,0)[0].flag}
    ensures {result==0}
{
    return payload(r,Reply::Ready,0)[0].value;
}
fn main()->u64 {return 0;}

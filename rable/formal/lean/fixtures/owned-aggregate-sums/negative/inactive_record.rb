struct Slot{value:u64}
enum Reply{Empty,Ready(Slot)}
#[verified]
fn bad(r:Reply)->u64 requires {is_variant(r,Reply::Empty)} {
    return payload(r,Reply::Ready,0).value;
}
fn main()->u64 {return 0;}

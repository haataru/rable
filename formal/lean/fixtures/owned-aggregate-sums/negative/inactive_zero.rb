enum Reply{Empty,Zero([u8;0])}
#[verified]
fn bad(r:Reply)->u64 requires {is_variant(r,Reply::Empty)} {
    return payload(r,Reply::Zero,0).len();
}
fn main()->u64 {return 0;}

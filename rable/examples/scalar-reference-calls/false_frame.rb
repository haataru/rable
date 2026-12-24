// This incorrect frame must not be used by callers.
#[total] fn clobber(p:&mut u8) ensures {*p==old(*p)} { *p=0; }
fn main()->u8 { let mut x:u8=1; clobber(&mut x); return x; }

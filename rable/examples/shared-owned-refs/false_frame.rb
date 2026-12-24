struct R{value:u8}
#[verified] #[total]
fn bad(p:&R)->u8 ensures{result==old(*p).value}{return 0;}
fn main()->u8 {let r=new R{value:1};return bad(&r);}

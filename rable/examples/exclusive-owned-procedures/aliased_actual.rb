struct R{value:u8}
#[verified] #[total]
fn replace(p:&mut R,value:u8) ensures{(*p).value==value} {(*p).value=value;}
fn main()->u8 {
    let mut r=new R{value:1};
    replace(&mut r,r.value);
    return r.value;
}

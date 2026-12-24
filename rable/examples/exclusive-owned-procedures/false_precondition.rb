struct R{value:u8}
#[verified] #[total]
fn advance(p:&mut R)
    requires{(*p).value<255}
    ensures{(*p).value==old(*p).value+1}
{
    (*p).value=(*p).value+1;
}
fn main()->u8 {
    let mut r=new R{value:255};
    advance(&mut r);
    return r.value;
}

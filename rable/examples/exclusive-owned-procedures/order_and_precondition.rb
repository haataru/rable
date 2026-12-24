struct R{value:u8}
#[verified] #[total]
fn add_into(input:u8,p:&mut R)
    requires { input<=100 && (*p).value<=100 }
    ensures { (*p).value == old(*p).value+input }
{
    (*p).value=(*p).value+input;
}
#[verified] #[total]
fn relay(p:&mut R)
    requires{(*p).value<=100}
    ensures{(*p).value==old(*p).value+old(*p).value}
{
    let earlier=(*p).value;
    return add_into(earlier,p);
}
#[verified] fn main()->u8 ensures{result==42} {
    let mut r=new R{value:21};
    let copy=r;
    relay(&mut r);
    assert(copy.value==21);
    return r.value;
}

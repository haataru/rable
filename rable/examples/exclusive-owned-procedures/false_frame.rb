struct R{a:u8,b:u8}
#[verified] #[total]
fn bad(x:&mut R,n:u8)
    ensures{(*x).a==n && (*x).b==old(*x).b}
{
    (*x).a=n;
    (*x).b=0;
}
fn main()->u8 {let mut r=new R{a:1,b:2};bad(&mut r,7);return r.b;}

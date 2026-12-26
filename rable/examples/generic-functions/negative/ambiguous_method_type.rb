struct Tag{x:u8}
impl Tag{
    #[total]
    fn same<T>(self:Tag,a:T,b:T)->T {return a;}
}
fn main()->u8{
    let t:Tag=new Tag{x:1};
    let a:u8=1;
    let b:i8=1;
    return t.same(a,b);
}

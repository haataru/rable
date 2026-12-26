struct Tag{x:u8}
impl Tag{
    #[verified]
    #[total]
    fn wrong<T>(self:Tag,x:T)->T ensures {result!=old(x)} {return x;}
}
#[verified]
fn main()->u16 {
    let t:Tag=new Tag{x:1};
    let x:u16=42;
    return t.wrong(x);
}

#[verified] #[total]
fn bad(x:u8)->u8
    requires {x==255}
    ensures {((old(x)+1) & old(x)) == 0}
{
    return x;
}
fn main()->i64 {return 0;}

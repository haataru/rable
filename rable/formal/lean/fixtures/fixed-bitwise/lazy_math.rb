#[verified] #[total]
fn lazy(x:u8,i:u64)->bool
    requires {i == 8}
    ensures {result && (true || (old(x) << old(i)) == old(x))}
{
    return true;
}
#[verified]
fn main()->bool ensures {result} {return lazy(1,8);}

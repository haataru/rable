struct Bank<const N:u64>{active:u64}
#[verified]
#[total]
fn free<const N:u64>(a:Bank<const N>)->u64
    requires{a.active<=N}
    ensures{result==N-old(a).active}
{return N-a.active;}
#[verified]
fn main()->u64 {
    let a=new Bank<const 2>{active:3};
    return free(a);
}

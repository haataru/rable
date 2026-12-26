// Equal-layout nominal types still have distinct const identities.
struct Bank<const N:u64>{tag:u8}
#[total]
fn same<const N:u64>(a:Bank<const N>,b:Bank<const N>)->u64{return N;}
fn main()->u64 {
    let a=new Bank<const 1>{tag:0};
    let b=new Bank<const 2>{tag:0};
    return same(a,b);
}

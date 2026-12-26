#[verified]
#[total]
fn wrong<const N:u64>(x:[u8;N])->u64 ensures{result!=N}{return N;}
#[verified]
fn main()->u64 {
    let a:[u8;2]=[1,2];
    return wrong(a);
}

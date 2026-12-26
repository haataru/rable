#[total]
fn count<T,const N:u64>(a:[T;N],b:[T;N])->u64{return N;}
fn main()->u64 {
    let a:[u8;1]=[0];
    let b:[u8;2]=[0,0];
    return count(a,b);
}

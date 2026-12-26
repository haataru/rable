struct Short{bytes:[u8;1]}
struct Long{bytes:[u8;2]}
#[total]
fn same<T,const N:u64>(a:[T;N],b:[T;N])->u64{return N;}
fn main()->u64 {
    let a=new Short{bytes:[0]};
    let b=new Long{bytes:[0,0]};
    return same(a.bytes,b.bytes);
}

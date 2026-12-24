#[verified] #[total]
fn begin(r:&mut[u64;1])->u64 ensures {(*r)[0]==1 && result==0} {(*r)[0]=1;return 0;}
#[verified] #[total]
fn finish(r:&mut[u64;1])->u64 requires {(*r)[0]==0} ensures {result==2} {return 2;}
#[verified]
fn main()->u64 {
    let mut a:[u64;1]=[0];
    for i:u64 in begin(&mut a)..finish(&mut a) {}
    return 0;
}

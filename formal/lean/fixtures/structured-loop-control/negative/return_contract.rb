#[verified] #[total]
fn main()->u64 ensures {result==0} {
    for i:u64 in 3..4 {return i;}
    return 0;
}

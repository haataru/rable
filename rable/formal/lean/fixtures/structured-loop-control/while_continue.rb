#[verified] #[total]
fn count()->u64 ensures {result==3} {
    let mut i:u64=0;
    let mut taken:u64=0;
    while i<4
        invariant {i<=4 && ((i<2 && taken==i)||(i>=2 && taken+1==i))}
        decreases {4-i}
    {
        i=i+1;
        if i==2 {continue;}
        taken=taken+1;
    }
    return taken;
}
#[verified]
fn main()->u64 ensures {result==42} {return count()+39;}

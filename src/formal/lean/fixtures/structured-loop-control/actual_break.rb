#[verified] #[total]
fn whileBreak()->u64 ensures {result==1} {
    let mut i:u64=0;
    while i<10 invariant{i==0} decreases{10-i} {
        i=1;
        break;
    }
    assert(i<10 && i!=0);
    return i;
}

#[verified] #[total]
fn rangeBreak()->u64 ensures {result==1} {
    let mut n:u64=0;
    for i:u64 in 0..3 invariant{n==0} {
        n=1;
        break;
    }
    return n;
}
#[verified]
fn main()->u64 ensures {result==42} {return whileBreak()+rangeBreak()+40;}

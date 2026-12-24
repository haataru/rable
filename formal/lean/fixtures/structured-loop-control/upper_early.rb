const MAX:u64=18446744073709551615;
#[verified] #[total]
fn maxContinue()->u64 ensures {result==1} {
    let mut count:u64=0;
    for i:u64 in MAX-1..MAX invariant{count==i-(MAX-1)} {
        count=count+1;
        continue;
    }
    return count;
}
#[verified] #[total]
fn maxBreak()->u64 ensures {result==MAX-1} {
    let mut saved:u64=0;
    for i:u64 in MAX-1..MAX invariant{i==MAX-1 && saved==0} {
        saved=i;
        break;
    }
    return saved;
}
#[verified] #[total]
fn early()->u64 ensures {result==9} {
    for i:u64 in 8..10 invariant{i==8} {
        for j:u64 in 1..3 invariant{j==1} {return i+j;}
        return 0;
    }
    return 0;
}
#[verified]
fn main()->u64 ensures {result==18446744073709551614} {
    assert(maxContinue()==1 && early()==9);
    return maxBreak();
}

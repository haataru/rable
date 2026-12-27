// The compiler owns the fixed input.txt acquisition, not these pure roots.
struct State { count:u64, check:u64 }

#[verified] #[total]
fn add_word(start:u64, word:u64, used:u64)->u64
    requires{start<=127}
    requires{used<=8}
    ensures{result<=127}
{
    let mut sum:u64=start;
    let mut value:u64=word;
    for i:u64 in 0..used invariant{sum<=127} {
        sum=(sum+value%256)%128;
        value=value/256;
    }
    return sum;
}

#[verified] #[total]
fn fold_init()->State {
    return new State{count:0,check:0};
}

#[verified] #[total]
fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096}
    requires{s.check<=127}
    requires{used>=1 && used<=16}
{
    let mut count:u64=s.count+used;
    if count>4096 {count=4096;}
    let mut sum:u64=s.check;
    if used<=8 {
        sum=add_word(sum,lo,used);
    } else {
        sum=add_word(sum,lo,8);
        sum=add_word(sum,hi,used-8);
    }
    return new State{count:count,check:sum};
}

#[verified] #[total]
fn fold_finish(last:State)->u8
    requires{last.check<=127}
    ensures{result<=127}
{
    return cast::<u8>(last.check);
}


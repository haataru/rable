mod constants;
use crate::constants::START as i;
use crate::constants::START;

#[verified]
fn main()->u64 ensures {result==42} {
    let mut count:u64=0;
    let frame:[u64;2]=[12,23];
    for i:u64 in i..i+2
        invariant {count==2*(i-START)}
        invariant {frame[0]==12 && frame[1]==23}
    {
        let outer:u64=i;
        for i:u64 in i..i+1
            invariant {count==2*(outer-START)+(i-outer)}
        {
            count=count+1;
        }
        count=count+1;
    }
    assert(count==4 && i==3);
    return count+i+frame[0]+frame[1];
}

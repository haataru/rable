use crate::state::Buffer;

#[verified] #[total]
pub fn push(b:Buffer,v:u16)->Buffer
    requires {b.head<4 && b.count<=4}
    ensures {result.head==old(b).head && result.last==old(b).last}
    ensures {(old(b).count==4 && !result.ok && result.count==4) || (old(b).count<4 && result.ok && result.count==old(b).count+1)}
    ensures {old(b).count==4 || old(b).head+old(b).count>=4 || result.data[old(b).head+old(b).count]==v}
    ensures {old(b).count==4 || old(b).head+old(b).count<4 || result.data[old(b).head+old(b).count-4]==v}
    ensures {forall i:u64 in 0..4 {
        (old(b).count<4 && ((old(b).head+old(b).count<4 && i==old(b).head+old(b).count) ||
        (old(b).head+old(b).count>=4 && i==old(b).head+old(b).count-4))) ||
        result.data[i]==old(b).data[i]
    }}
{
    let mut next:Buffer=b;
    if next.count==4 {
        next.ok=false;
        return next;
    }
    let mut tail:u64=next.head+next.count;
    if tail>=4 {tail=tail-4;}
    next.data[tail]=v;
    next.count=next.count+1;
    next.ok=true;
    return next;
}

#[verified] #[total]
pub fn pop(b:Buffer)->Buffer
    requires {b.head<4 && b.count<=4}
    ensures {(old(b).count==0 && !result.ok && result.count==0) || (old(b).count>0 && result.ok && result.count==old(b).count-1)}
    ensures {old(b).count!=0 || (result.head==old(b).head && result.last==old(b).last)}
    ensures {old(b).count==0 || result.last==old(b).data[old(b).head]}
    ensures {old(b).count==0 || old(b).head==3 || result.head==old(b).head+1}
    ensures {old(b).count==0 || old(b).head!=3 || result.head==0}
    ensures {forall i:u64 in 0..4 {result.data[i]==old(b).data[i]}}
{
    let mut next:Buffer=b;
    if next.count==0 {
        next.ok=false;
        return next;
    }
    next.last=next.data[next.head];
    if next.head==3 {next.head=0;} else {next.head=next.head+1;}
    next.count=next.count-1;
    next.ok=true;
    return next;
}

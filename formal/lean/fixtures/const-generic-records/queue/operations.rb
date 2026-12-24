use crate::geometry::Ring;
use crate::geometry::CAP;
use crate::geometry::SAME;

#[verified] #[total]
pub fn push(input:Ring<u64,const CAP>,value:u64)->Ring<u64,const SAME>
    requires {input.head<CAP && input.count<CAP}
    ensures {result.head==old(input).head && result.count==old(input).count+1}
    ensures {old(input).head+old(input).count>=CAP ||
             result.data[old(input).head+old(input).count]==value}
    ensures {old(input).head+old(input).count<CAP ||
             result.data[old(input).head+old(input).count-CAP]==value}
    ensures {forall i:u64 in 0..CAP {
        (old(input).head+old(input).count<CAP && i==old(input).head+old(input).count) ||
        (old(input).head+old(input).count>=CAP && i==old(input).head+old(input).count-CAP) ||
        result.data[i]==old(input).data[i]
    }}
{
    let mut out=input;
    let mut tail:u64=out.head+out.count;
    if tail>=CAP {tail=tail-CAP;}
    out.data[tail]=value;
    out.count=out.count+1;
    return out;
}

#[verified] #[total]
pub fn keep<T>(input:Ring<T,const CAP>)->Ring<T,const SAME>
    ensures {result.count==old(input).count}
    ensures {result.head==old(input).head}
    ensures {forall i:u64 in 0..CAP {result.data[i]==old(input).data[i]}}
{
    return input;
}

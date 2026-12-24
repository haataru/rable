struct Pair{left:u64,right:u64}
#[verified] #[total]
fn replace(source:[Pair;2],idx:u64,value:Pair)->[Pair;2]
    requires {idx<2}
    ensures {result[idx].left==value.left && result[idx].right==value.right}
    ensures {forall k:u64 in 0..2 {
        k==idx || (result[k].left==old(source)[k].left && result[k].right==old(source)[k].right)
    }}
{
    let mut copy=source;
    copy[idx]=value;
    return copy;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let original:[Pair;2]=[new Pair{left:10,right:20},new Pair{left:1,right:2}];
    let updated=replace(original,1,new Pair{left:12,right:30});
    assert(updated[0].left==10 && updated[0].right==20);
    assert(original[1].left==1 && original[1].right==2);
    return updated[1].left+updated[1].right;
}

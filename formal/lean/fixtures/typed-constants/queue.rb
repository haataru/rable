const CAPACITY:u64=4;
struct Queue{data:[u64;CAPACITY],head:u64,count:u64}

#[total]
fn push(queue:Queue,value:u64)->Queue
    requires {queue.head<CAPACITY && queue.count<CAPACITY}
    ensures {result.head==old(queue).head}
    ensures {result.count==old(queue).count+1}
    ensures {
        (old(queue).head+old(queue).count<CAPACITY && result.data[old(queue).head+old(queue).count]==value) ||
        (old(queue).head+old(queue).count>=CAPACITY && result.data[old(queue).head+old(queue).count-CAPACITY]==value)
    }
    ensures {forall i:u64 in 0..CAPACITY {
        (old(queue).head+old(queue).count<CAPACITY && i==old(queue).head+old(queue).count) ||
        (old(queue).head+old(queue).count>=CAPACITY && i==old(queue).head+old(queue).count-CAPACITY) ||
        result.data[i]==old(queue).data[i]
    }}
{
    let mut next:Queue=queue;
    let mut tail:u64=next.head+next.count;
    if tail>=CAPACITY {tail=tail-CAPACITY;}
    next.data[tail]=value;
    next.count=next.count+1;
    return next;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let empty:Queue=new Queue{data:[0,0,0,0],head:3,count:0};
    let once:Queue=push(empty,11);
    let twice:Queue=push(once,31);
    assert(twice.count==2);
    return twice.data[3]+twice.data[0];
}

const CAPACITY:u64=4;
struct Queue{data:[u64;CAPACITY],head:u64,count:u64}

#[total]
fn push(mut queue:Queue,value:u64)->Queue
    requires {queue.head<CAPACITY && queue.count<CAPACITY}
    ensures {result.head==old(queue).head}
    ensures {result.count==old(queue).count+1}
    ensures {result.data[(old(queue).head+old(queue).count)%CAPACITY]==value}
    ensures {forall i:u64 in 0..CAPACITY { i==(old(queue).head+old(queue).count)%CAPACITY || result.data[i]==old(queue).data[i] }}
{
    let tail:u64=(queue.head+queue.count)%CAPACITY;
    queue.data[tail]=value;
    queue.count=queue.count+1;
    return queue;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let empty:Queue=new Queue{data:[0,0,0,0],head:3,count:0};
    let once:Queue=push(empty,11);
    let twice:Queue=push(once,31);
    assert(twice.count==2);
    return twice.data[3]+twice.data[0];
}

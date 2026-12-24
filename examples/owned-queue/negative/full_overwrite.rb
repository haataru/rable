struct Queue { data: [u16; 4], head: u64, count: u64 }
#[verified] #[total]
fn wrong(q: Queue) -> Queue
    requires { q.head == 1 && q.count == 4 && q.data[1] == 7 }
    ensures { forall k: u64 in 0..4 { result.data[k] == old(q).data[k] } }
{
    let mut copied: Queue = q;
    copied.data[copied.head] = 99;
    return copied;
}

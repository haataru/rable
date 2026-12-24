mod state;
mod operations;
use crate::state::Buffer;
use crate::operations::push;
use crate::operations::pop;

#[verified] #[total]
fn observed_queue()->i64 ensures {result==110} {
    let empty:Buffer=new Buffer{data:[0,0,0,0],head:3,count:0,last:0,ok:false};
    let a=push(empty,11);
    let b=push(a,22);
    let c=push(b,33);
    let d=push(c,44);
    let full=push(d,55);
    assert(!full.ok && full.count==4);
    assert(a.data[3]==11 && b.data[0]==22);
    let p=pop(full);
    let q=pop(p);
    let r=pop(q);
    let s=pop(r);
    let final_state=pop(s);
    assert(p.ok && q.ok && r.ok && s.ok && !final_state.ok);
    assert(final_state.count==0 && final_state.head==3);
    return cast::<i64>(p.last)+cast::<i64>(q.last)+cast::<i64>(r.last)+cast::<i64>(s.last);
}

#[verified]
fn main()->i64 ensures {result==110} {return observed_queue();}

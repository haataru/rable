const CAP:u64=2;
struct Cell<T>{value:T}
struct Panel<T,const N:u64>{cells:[Cell<T>;N],tag:u64}
enum Reply<T>{Empty,Ready(T)}

#[verified] #[total]
fn pack(p:Panel<u64,const CAP>)->Reply<Panel<u64,const 2>>
    ensures {is_variant(result,Reply::<Panel<u64,const CAP>>::Ready)}
    ensures {payload(result,Reply::<Panel<u64,const CAP>>::Ready,0).cells[1].value==old(p).cells[1].value}
{
    return Reply::<Panel<u64,const 2>>::Ready(p);
}
#[verified]
fn main()->u64 ensures {result==9223372036854775808} {
    let mut p:Panel<u64,const CAP> =new Panel<u64,const 2>{
        cells:[new Cell<u64>{value:1},new Cell<u64>{value:9223372036854775808}],
        tag:42
    };
    let r=pack(p);
    p.cells[1]=new Cell<u64>{value:0};
    return payload(r,Reply::<Panel<u64,const 2>>::Ready,0).cells[1].value;
}

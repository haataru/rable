const WIDTH:u64=2;
struct Inner<const N:u64>{data:[u8;N],flag:bool}
struct Outer<const N:u64>{child:[Inner<const 1>;N],marker:u64}

#[verified] #[total]
fn read(x:Outer<const WIDTH>)->u64
    ensures {result==old(x).marker}
{
    assert(x.child.len()==2);
    assert(x.child[0].data.len()==1 && x.child[1].data.len()==1);
    return x.marker;
}

#[verified]
fn main()->u64 ensures {result==42} {
    let v:Outer<const WIDTH> = new Outer<const 2>{
        child:[
            new Inner<const 1>{data:[11],flag:false},
            new Inner<const 1>{data:[29],flag:true}
        ],
        marker:42
    };
    assert(v.child[0].data[0]==11 && !v.child[0].flag);
    assert(v.child[1].data[0]==29 && v.child[1].flag);
    return read(v);
}

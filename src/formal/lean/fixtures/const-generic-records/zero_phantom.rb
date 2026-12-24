struct Buffer<T,const N:u64>{data:[T;N],live:bool}
struct Phantom<const N:u64>{flag:bool}

#[verified] #[total]
fn emptyRead(x:Buffer<u16,const 0>)->bool ensures {result==x.live} {return x.live;}
#[verified] #[total]
fn p0(x:Phantom<const 0>)->bool ensures {result==x.flag} {return x.flag;}
#[verified] #[total]
fn p1(x:Phantom<const 1>)->bool ensures {result==x.flag} {return x.flag;}

#[verified]
fn main()->u64 ensures {result==42} {
    let empty=new Buffer<u16,const 0>{data:[],live:true};
    let zero=new Phantom<const 0>{flag:true};
    let one=new Phantom<const 1>{flag:false};
    assert(empty.data.len()==0 && emptyRead(empty));
    assert(p0(zero) && !p1(one));
    return 42;
}

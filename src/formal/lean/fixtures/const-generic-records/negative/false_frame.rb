struct Buffer<const N:u64>{data:[u64;N],flag:bool}
#[verified] #[total]
fn bad(x:Buffer<const 2>)->Buffer<const 2> ensures {result.data[1]==old(x).data[1]}{
    let mut out=x;out.data[1]=99;return out;
}
fn main()->u64{return 0;}

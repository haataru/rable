struct Buffer<T,const N:u64>{data:[T;N],live:bool}
fn main()->u64 {
    let a:Buffer<u16,const 0> = new Buffer<i16,const 0>{data:[],live:true};
    return 0;
}

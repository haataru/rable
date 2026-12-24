struct Buffer<T,const N:u64>{data:[T;N],live:bool}
fn wrong(n:u64) {
    let a:Buffer<u8,const n> = new Buffer<u8,const n>{data:[1],live:true};
}

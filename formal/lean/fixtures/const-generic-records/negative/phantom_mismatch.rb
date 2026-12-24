struct Phantom<const N:u64>{flag:bool}
#[total]
fn readZero(a:Phantom<const 0>)->bool{return a.flag;}
fn main()->u64 {
    let a=new Phantom<const 1>{flag:true};
    if readZero(a){return 1;}else{return 0;}
}

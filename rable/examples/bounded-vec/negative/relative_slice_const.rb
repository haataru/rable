#[verified]
#[total]
fn nth<T,const I:u64>(view:&[T])->T
    requires {I < (*view).len()}
    ensures {result==old(*view)[I]}
{return (*view)[I];}
fn main()->u16{
    let data:[u16;4]=[0,1,2,3];
    return nth::<u16,const 2>(&data[1..3]);
}

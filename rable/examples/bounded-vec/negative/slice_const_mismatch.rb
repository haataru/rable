#[total]
fn nth<T,const I:u64>(view:&[T])->T
    requires {I < (*view).len()}
    ensures {result==old(*view)[I]}
{return (*view)[I];}
fn main()->i16{
    let data:[u16;2]=[0,1];
    return nth::<i16,const 0>(&data[0..1]);
}

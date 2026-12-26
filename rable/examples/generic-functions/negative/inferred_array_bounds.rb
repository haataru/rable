struct Batch{readings:[i16;2]}
#[verified] #[total]
fn identity<T>(value:T)->T ensures{result==old(value)}{return value;}
#[verified]
fn main()->i16{
    let batch=new Batch{readings:[19,23]};
    return identity(batch.readings[2]);
}

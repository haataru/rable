struct Box<T>{value:T}
#[verified]
#[total]
fn wrong<T>(x:Box<Box<T>>)->T ensures {result!=old(x).value.value}
{return x.value.value;}
#[verified]
fn main()->u16 {
    let inner:Box<u16>=new Box<u16>{value:42};
    let outer:Box<Box<u16>>=new Box<Box<u16>>{value:inner};
    return wrong(outer);
}

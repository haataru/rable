struct Box<T>{value:T}
#[verified]
#[total]
fn wrong<T>(x:Box<T>)->T ensures { result != old(x).value } { return x.value; }
#[verified]
fn main()->u16 {
    let x:Box<u16>=new Box<u16>{value:42};
    return wrong(x);
}

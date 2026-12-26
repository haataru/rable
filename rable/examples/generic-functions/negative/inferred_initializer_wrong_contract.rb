struct Box<T>{value:T}
#[verified]
#[total]
fn wrong<T>(v:Box<T>)->T ensures{result!=old(v).value} {return v.value;}
#[verified]
fn main()->u16 {
    let box_value=new Box<u16>{value:42};
    return wrong(box_value);
}

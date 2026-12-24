struct Box<T>{value:T}
struct Item{mark:u8}
struct Packet{item:Box<Item>, data:[u8;2]}

#[verified] #[total]
fn read(p:&Packet)->u8
    ensures {result==old(*p).item.value.mark && (*p).data[1]==old(*p).data[1]}
{
    return (*p).item.value.mark;
}

#[verified] #[total]
fn forward(p:&Packet)->u8 ensures{result==old(*p).item.value.mark} {
    return read(p);
}

#[verified] #[total]
fn at(p:&[Packet;2], i:u64)->u8
    requires{i<2}
    ensures{result==old(*p)[i].data[0]}
{
    return (*p)[i].data[0];
}

#[verified] #[total]
fn equal(a:&Packet,b:&Packet)->bool ensures{result==((*a).item.value.mark==(*b).item.value.mark)}{
    return (*a).item.value.mark==(*b).item.value.mark;
}

#[verified] fn main()->u8 ensures{result==42} {
    let mut p=new Packet{item:new Box<Item>{value:new Item{mark:17}},data:[25,0]};
    let mut result_value:u8=0;
    if true {
        let loan=&p;
        let x=forward(loan);
        let array:[Packet;2]=[*loan,*loan];
        if equal(loan,&p) {result_value=x+at(&array,1);}
    }
    p.item.value.mark=0;
    return result_value;
}

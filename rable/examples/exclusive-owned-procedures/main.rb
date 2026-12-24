struct Box<T>{value:T}
struct Item{mark:u8, unchanged:u8}
struct Row{item:Box<Item>}

#[verified] #[total]
fn replace(p:&mut Row, n:u8)
    ensures{(*p).item.value.mark==n && (*p).item.value.unchanged==old(*p).item.value.unchanged}
{
    (*p).item.value.mark=n;
    return;
}

#[verified] #[total]
fn forward(p:&mut Row,n:u8)
    ensures{(*p).item.value.mark==n && (*p).item.value.unchanged==old(*p).item.value.unchanged}
{
    replace(p,n);
}

#[verified] #[total]
fn update_cell(p:&mut [Row;1], n:u8)
    ensures{(*p)[0].item.value.mark==n &&
            (*p)[0].item.value.unchanged==old(*p)[0].item.value.unchanged}
{
    let mut row=(*p)[0];
    forward(&mut row,n);
    (*p)[0]=row;
}

#[verified] fn main()->u8 ensures{result==42} {
    let mut row=new Row{item:new Box<Item>{value:new Item{mark:1,unchanged:12}}};
    forward(&mut row,20);
    let mut rows:[Row;1]=[row];
    update_cell(&mut rows,30);
    assert(row.item.value.mark==20);
    return rows[0].item.value.mark+rows[0].item.value.unchanged;
}

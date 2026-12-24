const N:u64=2;
struct Cell{value:u64,valid:bool}
struct Group{cells:[Cell;N],meta:[u8;2]}
struct Outer{head:u64,groups:[Group;N],tail:u64}

#[verified]
fn main()->u64 ensures {result==9223372036854775808} {
    let a:Group=new Group{cells:[new Cell{value:17,valid:true},new Cell{value:2,valid:false}],meta:[1,2]};
    let b:Group=new Group{cells:[new Cell{value:8,valid:false},new Cell{value:9223372036854775808,valid:true}],meta:[3,4]};
    let mut table:Outer=new Outer{head:9,groups:[a,b],tail:10};
    let before=table.groups[0];
    table.groups[0]=table.groups[1];
    assert(table.groups[0].meta[1]==4 && table.groups[1].cells[0].value==8);
    assert(before.cells[0].value==17 && before.meta[0]==1);
    assert(table.head==9 && table.tail==10);
    return table.groups[0].cells[1].value;
}

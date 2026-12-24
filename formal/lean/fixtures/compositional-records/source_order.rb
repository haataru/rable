struct Child { value:i64 }
struct Parent { flag:i64, child:Child }

#[verified] #[total]
fn change(r:&mut [i64;1])->i64
    ensures {(*r)[0]==9 && result==9}
{
    (*r)[0]=9;
    return 9;
}

#[verified]
fn main()->i64 ensures {result==29} {
    let mut data:[i64;1]=[2];
    let parent:Parent = new Parent{
        child:new Child{value:data[0]},
        flag:change(&mut data),
    };
    assert(data[0]==9);
    return parent.child.value*10+parent.flag;
}

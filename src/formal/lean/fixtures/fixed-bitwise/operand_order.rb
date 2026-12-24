#[verified] #[total]
fn change(r:&mut [u8;1])->u8
    ensures {(*r)[0]==2 && result==4}
{
    (*r)[0]=2;
    return 4;
}
#[verified]
fn main()->u8 ensures {result==5} {
    let mut data:[u8;1]=[1];
    let word=data[0] | change(&mut data);
    assert(data[0]==2);
    return word;
}

#[verified]
fn main()->u64 ensures {result==42} {
    let mut data:[u64;3]=[0,0,10];
    for i:u64 in 0..3 invariant{forall k:u64 in 0..i {data[k]==1}} {
        let view:&mut [u64]=&mut data[0..3];
        view[i]=1;
        if i<2 {continue;}
        break;
    }
    assert(data[0]==1 && data[1]==1 && data[2]==1);
    data[2]=40;
    return data[0]+data[1]+data[2];
}

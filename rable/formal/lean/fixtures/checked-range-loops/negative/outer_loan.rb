fn main()->u64 {
    let mut data:[u64;2]=[1,2];
    let alias=&data;
    for i:u64 in 0..2 {data[i]=0;}
    return (*alias)[0];
}

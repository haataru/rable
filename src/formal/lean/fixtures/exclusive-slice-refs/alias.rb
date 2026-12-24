#[verified] #[total]
fn both(a:&mut [i64],b:&mut [i64]) { return; }

#[verified]
fn main()->i64 {
    let mut data:[i64;2] = [10,20];
    both(&mut data[0..1],&mut data[1..2]);
    return 0;
}

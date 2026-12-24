#[verified] #[total]
fn first(r:&[i64;4])->i64 { return (*r)[0]; }

#[verified]
fn main()->i64 {
    let data:[i64;3] = [1,2,3];
    return first(&data);
}

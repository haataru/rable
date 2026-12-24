#[verified]
#[total]
fn copied(r: &[i64; 4]) -> [i64; 4]
    ensures { forall i: u64 in 0..4 { result[i] == old(*r)[i] } }
{
    return *r;
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let data: [i64; 4] = [12, 2, 3, 4];
    let mut result_array: [i64; 4] = copied(&data);
    result_array[0] = 30;
    return data[0] + result_array[0];
}

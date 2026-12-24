#[total]
fn wrong(i:u64)->u8
    requires { i == 7 }
{
    let bytes:[u8;7] = [0,0,0,0,0,0,0];
    for k:u64 in i..8 {
        return bytes[k];
    }
    return 0;
}

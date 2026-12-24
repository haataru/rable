struct Cells { data: [u16; 2] }
struct Buffer { storage: Cells }
#[verified] #[total]
fn wrong(input: Buffer) -> Buffer
    requires { input.storage.data[1] == 7 }
    ensures { result.storage.data[1] == old(input).storage.data[1] }
{
    let mut r: Buffer = input;
    r.storage.data[1] = 42;
    return r;
}

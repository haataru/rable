struct Cells { data: [u16; 2] }
struct Buffer { storage: Cells, adjacent: u16 }
#[verified] #[total]
fn wrong(input: Buffer, i: u64) -> Buffer
    requires { i == 2 }
{
    let mut copied: Buffer = input;
    // The index is in the parent flattened storage, but not this field.
    copied.storage.data[i] = 42;
    return copied;
}

struct Buffer { data: [u16; 2] }
#[verified]
fn main() -> u16
    ensures { result == 42 }
{
    let mut r: Buffer = new Buffer { data: [1, 2] };
    let old_cells: [u16; 2] = r.data;
    r.data[0] = 42;
    return old_cells[0];
}

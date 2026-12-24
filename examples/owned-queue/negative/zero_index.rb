struct Empty { cells: [u16; 0], valid: bool }
#[verified]
fn main() -> u16 {
    let mut r: Empty = new Empty { cells: [], valid: true };
    r.cells[0] = 42;
    return 0;
}

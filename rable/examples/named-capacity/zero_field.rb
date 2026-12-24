const ZERO: u64 = 0;
struct Empty { cells: [u16; ZERO], valid: bool }
#[verified]
#[total]
fn main() -> bool ensures { result } {
    let mut value: Empty = new Empty { cells: [], valid: true };
    value.cells = [];
    assert(value.cells.len() == ZERO);
    return value.valid;
}

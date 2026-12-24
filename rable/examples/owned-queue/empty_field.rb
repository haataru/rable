struct Empty { cells: [u16; 0], valid: bool }
#[verified]
#[total]
fn main() -> bool
    ensures { result }
{
    let mut state: Empty = new Empty { cells: [], valid: true };
    state.cells = [];
    assert(state.cells.len() == 0);
    return state.valid;
}

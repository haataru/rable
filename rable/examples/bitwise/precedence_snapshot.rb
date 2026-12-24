// Check source order (left value snapshotted before the right mutates a
// disjoint input), plus shifts/additions/bitwise/comparison precedence.
#[verified] #[total]
fn read(r: &[u8; 1]) -> u8
    ensures { result == old(*r)[0] }
{
    return (*r)[0];
}
#[verified] #[total]
fn change(r: &mut [u8; 1]) -> u8
    ensures { (*r)[0] == 16 }
    ensures { result == 3 }
{
    (*r)[0] = 16;
    return 3;
}
#[verified] #[total]
fn main() -> u8 ensures { result == 11 } {
    let mut cell: [u8; 1] = [8];
    let word: u8 = read(&cell) | change(&mut cell);
    assert(cell[0] == 16);
    assert(word == 11);
    let precedence: u8 = 1 + 1 << 2 | 1;
    assert(precedence == 9);
    assert((word & 3) == 3 && word != 0);
    return word;
}

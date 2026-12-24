const WORDS: u64 = 32;
const LAST: u64 = WORDS - 1;
struct Wide { cells: [u16; WORDS] }
#[verified]
#[total]
fn tail(value: Wide) -> u16
    ensures { result == old(value).cells[LAST] }
{
    return value.cells[LAST];
}
#[verified]
#[total]
fn main() -> u16 ensures { result == 65535 } {
    let data: Wide = new Wide { cells: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 65535] };
    return tail(data);
}

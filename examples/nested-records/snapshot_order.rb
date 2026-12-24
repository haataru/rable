struct Stamp<T> { generation: T }
struct Header { stamp: Stamp<u64>, active: bool }
// The first field in native layout is not the first initializer below.
struct Snapshot { observed: u64, header: Header }

#[verified]
#[total]
fn read_header(cell: &[u64; 1]) -> Header
    ensures { result.stamp.generation == old(*cell)[0] && result.active }
{
    return new Header {
        active: true,
        stamp: new Stamp<u64> { generation: (*cell)[0] }
    };
}

#[verified]
#[total]
fn advance(cell: &mut [u64; 1]) -> u64
    requires { (*cell)[0] < 18446744073709551615 }
    ensures { (*cell)[0] == old(*cell)[0] + 1 }
    ensures { result == (*cell)[0] }
{
    (*cell)[0] = (*cell)[0] + 1;
    return (*cell)[0];
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let mut cell: [u64; 1] = [41];
    // Capture an owned nested record before a later initializer mutates the
    // original array. Layout order must not reorder source evaluation.
    let saved: Snapshot = new Snapshot {
        header: read_header(&cell),
        observed: advance(&mut cell)
    };
    assert(saved.header.stamp.generation == 41);
    assert(saved.header.active);
    assert(saved.observed == 42);
    assert(cell[0] == 42);
    return saved.observed;
}

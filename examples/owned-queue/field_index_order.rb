struct Cells { data: [u16; 3] }
struct Buffer { storage: Cells, tag: bool }

#[verified]
#[total]
fn rhs(scratch: &mut [u64; 1]) -> u16
    requires { (*scratch)[0] == 0 }
    ensures { (*scratch)[0] == 1 }
    ensures { result == 42 }
{
    (*scratch)[0] = 1;
    return 42;
}

#[verified]
#[total]
fn index(scratch: &mut [u64; 1]) -> u64
    requires { (*scratch)[0] == 1 }
    ensures { (*scratch)[0] == 2 }
    ensures { result == 1 }
{
    (*scratch)[0] = 2;
    return 1;
}

#[verified]
#[total]
fn main() -> u16
    ensures { result == 42 }
{
    let mut buffer: Buffer = new Buffer { storage: new Cells { data: [7, 8, 9] }, tag: true };
    let mut scratch: [u64; 1] = [0];
    let backup: [u16; 3] = buffer.storage.data;
    // RHS is evaluated/snapshotted before the effectful index call.
    buffer.storage.data[index(&mut scratch)] = rhs(&mut scratch);
    assert(scratch[0] == 2);
    assert(buffer.storage.data[0] == 7);
    assert(buffer.storage.data[2] == 9);
    assert(buffer.tag);
    assert(backup[1] == 8);
    let captured: [u16; 3] = buffer.storage.data;
    // Replacing a whole array field is another owned snapshot update.
    buffer.storage.data = [1, 2, 3];
    assert(buffer.storage.data[1] == 2);
    assert(buffer.tag);
    return captured[1];
}

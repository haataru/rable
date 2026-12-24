#[verified]
#[total]
fn stamp_last(r: &mut [u16], value: u16)
    requires { 0 < (*r).len() }
    ensures { (*r).len() == old(*r).len() }
    ensures { (*r)[(*r).len() - 1] == value }
    ensures { forall k: u64 in 0..(*r).len() - 1 { (*r)[k] == old(*r)[k] } }
{
    (*r)[(*r).len() - 1] = value;
}

#[verified]
#[total]
fn no_op(r: &mut [u16])
    requires { (*r).len() == 0 }
    ensures { (*r).len() == old(*r).len() }
    ensures { forall k: u64 in 0..(*r).len() { (*r)[k] == old(*r)[k] } }
{
    return;
}

#[verified]
#[total]
fn main() -> u16
    ensures { result == 65535 }
{
    let mut data: [u16; 66] = [9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8];
    stamp_last(&mut data[1..65], 65535);
    no_op(&mut data[66..66]);
    assert(data[0] == 9 && data[1] == 1 && data[63] == 1 && data[65] == 8);
    return data[64];
}

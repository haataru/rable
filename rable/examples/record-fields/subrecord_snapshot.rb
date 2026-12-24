struct Inner { signed_value: i8, valid: bool }
struct Outer { inner: Inner, tail: u16 }

#[verified]
#[total]
fn next(cell: &mut [i8; 1]) -> Inner
    requires { (*cell)[0] > -128 }
    ensures { (*cell)[0] == old(*cell)[0] - 1 }
    ensures { result.signed_value == (*cell)[0] }
    ensures { result.valid }
{
    (*cell)[0] = (*cell)[0] - 1;
    return new Inner { signed_value: (*cell)[0], valid: true };
}

#[verified]
#[total]
fn main() -> i8
    ensures { result == -128 }
{
    let mut cell: [i8; 1] = [-127];
    let mut state: Outer = new Outer { inner: new Inner { signed_value: 7, valid: false }, tail: 65535 };
    let before: Outer = state;
    state.inner = next(&mut cell);
    let copied: Inner = state.inner;
    state.inner.valid = false;
    assert(before.inner.signed_value == 7);
    assert(!before.inner.valid);
    assert(state.tail == 65535);
    assert(copied.valid);
    assert(!state.inner.valid);
    assert(copied.signed_value == cell[0]);
    return state.inner.signed_value;
}

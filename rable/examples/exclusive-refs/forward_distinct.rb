#[verified]
#[total]
fn bump(r: &mut [i64; 2]) -> i64
    requires { 0 <= (*r)[0] && (*r)[0] <= 100 }
    ensures { (*r)[0] == old(*r)[0] + 1 }
    ensures { (*r)[1] == old(*r)[1] }
    ensures { result == (*r)[0] }
{
    (*r)[0] = (*r)[0] + 1;
    return (*r)[0];
}

#[verified]
#[total]
fn both(a: &mut [i64; 2], b: &mut [i64; 2]) -> i64
    requires { 0 <= (*a)[0] && (*a)[0] <= 100 }
    requires { 0 <= (*b)[0] && (*b)[0] <= 100 }
    ensures { (*a)[0] == old(*a)[0] + 1 }
    ensures { (*b)[0] == old(*b)[0] + 1 }
    ensures { (*a)[1] == old(*a)[1] }
    ensures { (*b)[1] == old(*b)[1] }
    ensures { result == (*a)[0] + (*b)[0] }
{
    let x: i64 = bump(a);
    let y: i64 = bump(b);
    return x + y;
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let mut left: [i64; 2] = [20, 1];
    let mut right: [i64; 2] = [20, 2];
    if true {
        let a = &mut left;
        let b = &mut right;
        let combined: i64 = both(a, b);
    }
    return left[0] + right[0];
}

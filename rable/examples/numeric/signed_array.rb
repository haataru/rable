#[verified]
#[total]
fn pick_if(values: [i8; 7], i: i64, select: bool) -> i8
    requires { 0 <= i && i < 7 }
    ensures { (!select && result == 0) || (select && result == old(values)[i]) }
{
    if select {
        return values[i];
    } else {
        return 0;
    }
}

#[verified]
fn main() -> i8
    ensures { result == -5 }
{
    let values: [i8; 7] = [1, -2, 3, -4, 5, 6, -5];
    return pick_if(values, 6, true);
}

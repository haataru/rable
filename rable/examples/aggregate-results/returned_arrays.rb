#[verified]
#[total]
fn reverse4(a: [i16; 4]) -> [i16; 4]
    ensures { result[0] == old(a)[3] }
    ensures { result[1] == old(a)[2] }
    ensures { result[2] == old(a)[1] }
    ensures { result[3] == old(a)[0] }
{
    return [a[3], a[2], a[1], a[0]];
}

#[verified]
fn main() -> i16
    ensures { result == 17 }
{
    let original: [i16; 4] = [1, 2, 3, 4];
    let mut a: [i16; 4] = reverse4(original);
    let b: [i16; 4] = reverse4(original);
    a[0] = 10;
    let x: i16 = reverse4(reverse4(original))[2];
    return a[0] + b[0] + x;
}

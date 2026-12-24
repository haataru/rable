#[verified]
#[total]
fn mutate(r: &mut [i64; 2]) -> i64
    ensures { (*r)[0] == 42 }
    ensures { (*r)[1] == old(*r)[1] }
    ensures { result == 1 }
{
    (*r)[0] = 42;
    return 1;
}

#[verified]
#[total]
fn first(snapshot: [i64; 2], ignored: i64) -> i64
    ensures { result == snapshot[0] }
{
    return snapshot[0];
}

#[verified]
fn main() -> i64
    ensures { result == 49 }
{
    let mut data: [i64; 2] = [7, 9];
    // Evaluate the by-value argument's array snapshot before the mutation
    // caused by the following argument.
    let before: i64 = first(data, mutate(&mut data));
    return before + data[0];
}

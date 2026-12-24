#[verified]
#[total]
fn copy_first(source: &[i64; 2], dest: &mut [i64; 2]) -> i64
    ensures { (*dest)[0] == (*source)[0] }
    ensures { (*dest)[1] == old(*dest)[1] }
    ensures { result == (*source)[0] }
{
    (*dest)[0] = (*source)[0];
    return (*dest)[0];
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let source: [i64; 2] = [42, 3];
    let mut target: [i64; 2] = [0, 7];
    let result_value: i64 = copy_first(&source, &mut target);
    if result_value == 42 && source[0] == 42 && target[1] == 7 {
        return target[0];
    } else {
        return 0;
    }
}

struct Reading { code: i16, active: bool }

#[verified]
#[total]
fn copy_reading(r: Reading) -> Reading
    ensures { result.code == old(r).code }
    ensures { result.active == old(r).active }
{
    return r;
}

#[verified]
#[total]
fn compute() -> i16
    ensures { result == 17 }
{
    let original: Reading = new Reading { active: true, code: 17 };
    let mut copied: Reading = copy_reading(original);
    let retained: Reading = copy_reading(copied);
    copied = new Reading { code: 0, active: false };
    if retained.active && !copied.active {
        return retained.code;
    } else {
        return 0;
    }
}

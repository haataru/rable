enum UnitTag { Only }
#[verified]
#[total]
fn value(x: UnitTag) -> i64
    ensures { result == 9 }
{
    match x {
        UnitTag::Only => { return 9; },
    }
}
#[verified]
fn main() -> i64
    ensures { result == 9 }
{
    return value(UnitTag::Only);
}

#[verified]
#[total]
fn same<T>(left:T, other:T) -> T
    ensures { result == old(left) }
{
    return left;
}

#[verified]
#[total]
fn choose<A,B>(left:A, other:B) -> A
    ensures { result == old(left) }
{
    return left;
}

const LIMIT:u32 = 4294967295;

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    let signed:i16 = -7;
    let flag = same(true,true);
    let mut reading:i64 = 0;
    {
        let signed:i8 = 42;
        reading = cast::<i64>(same(signed,0));
    }
    if flag && same(LIMIT,0) == 4294967295 && choose(signed,true) == -7 {
        return reading;
    }
    return 0;
}

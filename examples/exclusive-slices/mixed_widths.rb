#[verified]
#[total]
fn stamp_signed(words: &mut [i8], value: i8)
    requires { (*words).len() == 2 }
    ensures { (*words).len() == old(*words).len() }
    ensures { (*words)[0] == value && (*words)[1] == old(*words)[1] }
{
    (*words)[0] = value;
}

#[verified]
#[total]
fn mark_flag(flags: &mut [bool])
    requires { (*flags).len() == 2 }
    ensures { (*flags).len() == old(*flags).len() }
    ensures { (*flags)[0] == old(*flags)[0] && (*flags)[1] }
{
    (*flags)[1] = true;
}

#[verified]
#[total]
fn update(words: &mut [i8], flags: &mut [bool], source: &[u16]) -> i64
    requires { (*words).len() == 2 && (*flags).len() == 2 && (*source).len() == 1 }
    requires { (*source)[0] == 0 }
    ensures { (*words)[0] == -128 && (*words)[1] == old(*words)[1] }
    ensures { (*flags)[0] == old(*flags)[0] && (*flags)[1] }
    ensures { result == -128 }
{
    stamp_signed(words, -128);
    mark_flag(flags);
    return cast::<i64>((*words)[0]) + cast::<i64>((*source)[0]);
}

#[verified]
#[total]
fn main() -> i64
    ensures { result == -128 }
{
    let mut words: [i8; 4] = [9, 0, 3, 8];
    let mut flags: [bool; 4] = [true, false, false, false];
    let source: [u16; 3] = [7, 0, 8];
    let value: i64 = update(&mut words[1..3], &mut flags[1..3], &source[1..2]);
    assert(words[0] == 9 && words[1] == -128 && words[2] == 3 && words[3] == 8);
    assert(flags[0] && !flags[1] && flags[2] && !flags[3]);
    return value;
}

enum Reply { Fail(u8), Ok(i64, bool), Empty }

#[verified]
#[total]
fn echo(r: Reply) -> Reply
    ensures { result == old(r) }
{
    return r;
}

#[verified]
#[total]
fn code(r: Reply) -> i64
    ensures { !is_variant(r, Reply::Fail) || result == cast::<i64>(payload(r, Reply::Fail, 0)) }
    ensures { !is_variant(r, Reply::Empty) || result == 0 }
    ensures { !is_variant(r, Reply::Ok) || !payload(r, Reply::Ok, 1) || result == payload(r, Reply::Ok, 0) }
    ensures { !is_variant(r, Reply::Ok) || payload(r, Reply::Ok, 1) || result == 0 }
{
    match r {
        Reply::Ok(v, enabled) => {
            if enabled { return v; } else { return 0; }
        },
        Reply::Empty => { return 0; },
        Reply::Fail(n) => { return cast::<i64>(n); },
    }
}

#[verified]
fn main() -> i64
    ensures { result == -14 }
{
    let original: Reply = echo(Reply::Ok(-17, true));
    let mut copy: Reply = echo(original);
    copy = Reply::Fail(3);
    if original == Reply::Ok(-17, true) && copy == Reply::Fail(3) {
        return code(original) + code(copy) + code(Reply::Empty);
    } else {
        return 1;
    }
}

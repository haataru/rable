// Forward declaration: Outer depends on the later Inner, not source order.
enum Outer { Empty, Wrapped(Inner), Failed(u16) }
enum Inner { None, Some(i64) }

#[verified]
#[total]
fn wrap(v:i64) -> Outer
    ensures { is_variant(result, Outer::Wrapped) }
    ensures { is_variant(payload(result, Outer::Wrapped, 0), Inner::Some) }
    ensures { payload(payload(result, Outer::Wrapped, 0), Inner::Some, 0) == v }
{
    return Outer::Wrapped(Inner::Some(v));
}

#[verified]
#[total]
fn extract(x:Outer) -> i64
    ensures { !is_variant(x, Outer::Wrapped) ||
              !is_variant(payload(x, Outer::Wrapped, 0), Inner::Some) ||
              result == payload(payload(x, Outer::Wrapped, 0), Inner::Some, 0) }
    ensures { !is_variant(x, Outer::Wrapped) ||
              !is_variant(payload(x, Outer::Wrapped, 0), Inner::None) || result == 0 }
    ensures { !is_variant(x, Outer::Empty) || result == -1 }
    ensures { !is_variant(x, Outer::Failed) || result == cast::<i64>(payload(x, Outer::Failed, 0)) }
{
    match x {
        Outer::Empty => { return -1; },
        Outer::Wrapped(inner) => {
            match inner {
                Inner::None => { return 0; },
                Inner::Some(value) => { return value; },
            }
        },
        Outer::Failed(error) => { return cast::<i64>(error); },
    }
}

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    let original:Outer = wrap(-9223372036854775808);
    let mut copy:Outer = original;
    copy = Outer::Wrapped(Inner::None);
    if extract(original) == -9223372036854775808 && extract(copy) == 0 &&
       extract(Outer::Empty) == -1 && extract(Outer::Failed(65535)) == 65535 {
        return 42;
    }
    return 0;
}

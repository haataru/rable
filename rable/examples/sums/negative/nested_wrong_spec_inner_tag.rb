enum Outer { Wrapped(Inner), Failed(u16) }
enum Inner { None, Some(u8) }
#[verified]
#[total]
fn bad() -> Outer
    ensures { is_variant(result, Outer::Wrapped) }
    ensures { payload(payload(result, Outer::Wrapped, 0), Inner::Some, 0) == 0 }
{
    return Outer::Wrapped(Inner::None);
}
fn main() -> i64 { return 0; }

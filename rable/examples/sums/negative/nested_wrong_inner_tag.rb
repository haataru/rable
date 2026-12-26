enum Outer { Wrapped(Inner), Failed(u16) }
enum Inner { None, Some(u8) }
#[verified]
#[total]
fn bad(x:Outer) -> u8
    requires { is_variant(x, Outer::Wrapped) }
{
    // Knowing the outer tag is not evidence that the inner tag is Some.
    return payload(payload(x, Outer::Wrapped, 0), Inner::Some, 0);
}
fn main() -> u8 { return 0; }

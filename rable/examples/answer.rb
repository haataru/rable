// The ELF process exits with 42: nonzero is intentional.
#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    return 40 + 2;
}

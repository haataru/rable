#[verified]
#[total]
fn empty() -> [bool; 0]
    ensures { result.len() == 0 }
{
    return [];
}

#[verified]
#[total]
fn count(a: [bool; 0]) -> u64
    ensures { result == a.len() }
{
    return a.len();
}

#[verified]
fn main() -> u64
    ensures { result == 0 }
{
    return count(empty());
}

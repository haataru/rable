// 16 sum words + 15 scalar array words + hidden result pointer = 32.
enum Big { Packed(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) }

#[verified]
#[total]
fn mixed(b: Big, a: [u8; 15]) -> Big
    ensures { is_variant(result, Big::Packed) }
    ensures { payload(result, Big::Packed, 0) == payload(old(b), Big::Packed, 0) }
    ensures { payload(result, Big::Packed, 14) == cast::<i64>(a[14]) }
{
    return Big::Packed(payload(b, Big::Packed, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, cast::<i64>(a[14]));
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let b: Big = Big::Packed(12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    let a: [u8; 15] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 30];
    let out: Big = mixed(b, a);
    return payload(out, Big::Packed, 0) + payload(out, Big::Packed, 14);
}

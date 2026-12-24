enum Reading { Invalid, Valid(i8) }

#[verified]
#[total]
fn unwrap_or_zero(r: Reading) -> i8
    ensures { !is_variant(r, Reading::Valid) || result == payload(r, Reading::Valid, 0) }
    ensures { !is_variant(r, Reading::Invalid) || result == 0 }
{
    if is_variant(r, Reading::Valid) {
        return payload(r, Reading::Valid, 0);
    } else {
        return 0;
    }
}

#[verified]
fn main() -> i8
    ensures { result == -8 }
{
    let negative: Reading = Reading::Valid(-8);
    return unwrap_or_zero(negative) + unwrap_or_zero(Reading::Invalid);
}

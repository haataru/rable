#[verified] #[total]
fn double_small(x:i64)->i64
    requires {0 <= x && x <= 100}
    ensures {result == 2*x}
{
    return x+x;
}

#[verified] #[total]
fn boot_main()->i64 ensures {result == 42} {
    return double_small(21);
}

#[verified]
#[total]
fn local() -> i64 ensures { result == 22 } { return 22; }

#[verified]
#[total]
pub fn value() -> i64 ensures { result == 22 } { return local(); }

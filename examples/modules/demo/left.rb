#[verified]
#[total]
fn local() -> i64 ensures { result == 20 } { return 20; }

#[verified]
#[total]
pub fn value() -> i64 ensures { result == 20 } { return local(); }

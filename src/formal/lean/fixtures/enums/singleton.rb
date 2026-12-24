enum Token { Valid }
#[verified]
#[total]
fn check(t: Token) -> bool ensures { result } {
    match t { Token::Valid => { return true; } }
}
#[verified]
#[total]
fn main() -> i64 ensures { result == 1 } {
    if check(Token::Valid) { return 1; } else { return 0; }
}

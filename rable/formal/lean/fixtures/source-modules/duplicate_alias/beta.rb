#[total]
fn hidden(x:i64)->i64 requires { 0<=x && x<100 } ensures { result==x+2 } {
    return x+2;
}
#[total]
pub fn compute(x:i64)->i64 requires { 0<=x && x<100 } ensures { result==x+2 } {
    return hidden(x);
}

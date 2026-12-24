#[total]
fn hidden(x:i64)->i64 requires { 0<=x && x<100 } ensures { result==x+1 } {
    return x+1;
}
#[total]
pub fn compute(x:i64)->i64 requires { 0<=x && x<100 } ensures { result==x+1 } {
    return hidden(x);
}

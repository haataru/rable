#[total]
pub fn compute(x:i64)->i64 requires { x==10 } ensures { result==x+1 } {
    return x+2;
}

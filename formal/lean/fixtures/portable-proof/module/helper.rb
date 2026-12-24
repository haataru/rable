#[verified] #[total]
pub fn choose(flag:bool,x:i64)->i64
    requires {0<=x && x<=20}
    ensures {flag && result==x*2+1 || !flag && result==x}
{
    if flag {return x*2+1;} else {return x;}
}

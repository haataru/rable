use crate::types::Option;
use crate::types::Result;

#[total]
pub fn checked_bump(x:i64)->Result<i64,bool>
    ensures { !(0<=x && x<100) || result==Result::<i64,bool>::Ok(x+1) }
    ensures { (0<=x && x<100) || result==Result::<i64,bool>::Err(false) }
{
    if 0<=x && x<100 { return Result::<i64,bool>::Ok(x+1); }
    else { return Result::<i64,bool>::Err(false); }
}

#[total]
pub fn lookup(a:[i64;2],i:u64)->Option<i64>
    ensures { i>=2 || result==Option::<i64>::Some(a[i]) }
    ensures { i<2 || result==Option::<i64>::None }
{
    if i<2 { return Option::<i64>::Some(a[i]); }
    else { return Option::<i64>::None; }
}

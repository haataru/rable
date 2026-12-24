mod helper;
use crate::helper::choose;

#[verified]
fn main()->i64 ensures {result==42} {
    let a:i64=choose(true,20);
    let b:i64=choose(false,1);
    return a+b;
}

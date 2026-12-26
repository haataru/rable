struct Box<T> { value:T }
const CAP:u64 = 2;

#[verified]
#[total]
fn keep<T>(x:T, other:T)->T { return x; }

#[verified]
#[total]
fn main()->u64 {
    let left:Box<u64> = new Box<u64>{value:10};
    let right:Box<u64> = new Box<u64>{value:32};
    let first = keep(left,right);
    let a:[Box<u64>;CAP] = [left,right];
    let b:[Box<u64>;2] = [right,left];
    let copies = keep(a,b);
    let nums:[u64;CAP] = [first.value,copies[1].value];
    let aux:[u64;2] = [0,0];
    let exact = keep(nums,aux);
    if exact[0]<=18446744073709551615-exact[1] {
        return exact[0]+exact[1];
    }
    return 0;
}

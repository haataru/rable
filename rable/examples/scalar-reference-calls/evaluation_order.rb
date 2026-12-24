#[verified] #[total]
fn replace(p:&mut u8, value:u8)->u8 ensures {result==old(*p) && *p==value} {
    let v = *p;
    *p = value;
    return v;
}

#[verified] #[total]
fn second(first:u8, second:u8)->u8 ensures {result==second} {return second;}

#[verified] #[total]
fn before(x:u8, p:&mut u8)->u8 ensures {result==x && *p==8} {
    *p = 8;
    return x;
}

#[verified] #[total]
fn same(a:&u8,b:&u8)->bool ensures {result==(*a==*b)} {return *a==*b;}

#[verified] fn main()->u8 ensures {result==43} {
    let mut x:u8 = 3;
    // Evaluating earlier by-value arguments completes before later borrows.
    let p = before(x,&mut x);
    let q = second(replace(&mut x,32),x);
    let mut y:u8 = 0;
    if same(&x,&x) {
        let w = &mut y;
        let old_y = replace(w,8);
        return p + q + *w + old_y;
    }
    return 0;
}

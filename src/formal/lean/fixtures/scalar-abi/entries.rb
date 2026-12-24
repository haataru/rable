#[verified] #[total]
fn echo_i8(x:i8)->i8 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_i16(x:i16)->i16 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_i32(x:i32)->i32 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_i64(x:i64)->i64 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_u8(x:u8)->u8 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_u16(x:u16)->u16 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_u32(x:u32)->u32 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_u64(x:u64)->u64 ensures {result==old(x)} {return x;}

#[verified] #[total]
fn echo_bool(x:bool)->bool ensures {result==old(x)} {return x;}

#[verified] #[total]
fn eight_words(a:i8,b:u8,c:i16,d:u16,e:i32,f:u32,g:bool,h:u64)->u64
    ensures {result==0 || result==old(h)}
{
    if a==-128 && b==255 && c==-32768 && d==65535 && e==-2147483648 && f==4294967295 && g {
        return h;
    } else {
        return 0;
    }
}

#[verified] #[total]
fn unit_value(x:bool)->() ensures {true} {return;}

#[verified] #[total]
fn zero_words()->i64 requires {true} ensures {result == -9223372036854775808} {
    return -9223372036854775808;
}

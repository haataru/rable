// Pure fixtures for shared subslice specialization and concrete replay.
// No native entry, host operation, effect or file profile.
const START:u64=1;
const END:u64=4;
const INDEX:u64=2;

#[verified] #[total]
fn nth<T,const I:u64>(view:&[T])->T
    requires { I < (*view).len() }
    ensures { result == old(*view)[I] }
{ return (*view)[I]; }

#[verified] #[total]
fn window<T,const L:u64,const H:u64,const I:u64>(parent:&[T])->T
    requires { L <= H && H <= (*parent).len() }
    requires { I < H-L }
    ensures { result == old(*parent)[L+I] }
{ return nth::<T,const I>(&(*parent)[L..H]); }

#[verified] #[total]
fn nested<T,const A:u64,const B:u64,const I:u64>(parent:&[T])->T
    requires { A <= B && B <= (*parent).len() }
    requires { 3 <= B-A && I < 2 }
    ensures { result == old(*parent)[A+1+I] }
{ return window::<T,const 1,const 3,const I>(&(*parent)[A..B]); }

#[verified] #[total]
fn pair<T>(left:&[T],right:&[T])->[T;2]
    requires { (*left).len() > 0 && (*right).len() > 0 }
    ensures { result[0] == old(*left)[0] && result[1] == old(*right)[0] }
{ return [(*left)[0],(*right)[0]]; }

#[verified] #[total]
fn overlap<T,const N:u64>(parent:&[T])->[T;2]
    requires { N+3 <= (*parent).len() }
    ensures { result[0] == old(*parent)[N] && result[1] == old(*parent)[N+1] }
{ return pair::<T>(&(*parent)[N..N+2], &(*parent)[N+1..N+3]); }

#[verified] #[total]
fn length<T>(parent:&[T])->u64
    ensures { result == old(*parent).len() }
{ return (*parent).len(); }

#[verified] #[total]
fn empty<T,const L:u64>(parent:&[T])->u64
    requires { L <= (*parent).len() }
    ensures { result == 0 }
{ return length::<T>(&(*parent)[L..L]); }

#[verified] #[total]
fn select_i8(parent:&[i8])->i8
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<i8,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_i8(parent:&[i8])->i8
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<i8,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_i8(parent:&[i8])->[i8;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<i8,const 1>(parent); }

#[verified] #[total]
fn select_i16(parent:&[i16])->i16
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<i16,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_i16(parent:&[i16])->i16
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<i16,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_i16(parent:&[i16])->[i16;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<i16,const 1>(parent); }

#[verified] #[total]
fn select_i32(parent:&[i32])->i32
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<i32,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_i32(parent:&[i32])->i32
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<i32,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_i32(parent:&[i32])->[i32;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<i32,const 1>(parent); }

#[verified] #[total]
fn select_i64(parent:&[i64])->i64
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<i64,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_i64(parent:&[i64])->i64
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<i64,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_i64(parent:&[i64])->[i64;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<i64,const 1>(parent); }

#[verified] #[total]
fn select_u8(parent:&[u8])->u8
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<u8,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_u8(parent:&[u8])->u8
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<u8,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_u8(parent:&[u8])->[u8;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<u8,const 1>(parent); }

#[verified] #[total]
fn select_u16(parent:&[u16])->u16
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<u16,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_u16(parent:&[u16])->u16
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<u16,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_u16(parent:&[u16])->[u16;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<u16,const 1>(parent); }

#[verified] #[total]
fn select_u32(parent:&[u32])->u32
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<u32,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_u32(parent:&[u32])->u32
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<u32,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_u32(parent:&[u32])->[u32;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<u32,const 1>(parent); }

#[verified] #[total]
fn select_u64(parent:&[u64])->u64
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<u64,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_u64(parent:&[u64])->u64
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<u64,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_u64(parent:&[u64])->[u64;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<u64,const 1>(parent); }

#[verified] #[total]
fn select_bool(parent:&[bool])->bool
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<bool,const 1,const 4,const 2>(parent); }

#[verified] #[total]
fn nested_bool(parent:&[bool])->bool
    requires { 5 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return nested::<bool,const 1,const 5,const 1>(parent); }

#[verified] #[total]
fn overlap_bool(parent:&[bool])->[bool;2]
    requires { 4 <= (*parent).len() }
    ensures { result[0] == old(*parent)[1] && result[1] == old(*parent)[2] }
{ return overlap::<bool,const 1>(parent); }

#[verified] #[total]
fn select_named_u16(parent:&[u16])->u16
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[3] }
{ return window::<u16,const START,const END,const INDEX>(parent); }

#[verified] #[total]
fn select_other_u16(parent:&[u16])->u16
    requires { 4 <= (*parent).len() }
    ensures { result == old(*parent)[2] }
{ return window::<u16,const 1,const 4,const 1>(parent); }

#[verified] #[total]
fn maximum_const_u64(parent:&[u64])->u64
    requires { 32 <= (*parent).len() }
    ensures { result == old(*parent)[31] }
{ return window::<u64,const 0,const 32,const 31>(parent); }

#[verified] #[total]
fn empty_bool(parent:&[bool])->u64
    requires { 32 <= (*parent).len() }
    ensures { result == 0 }
{ return empty::<bool,const 32>(parent); }

#[verified] #[total]
fn empty_zero_bool(parent:&[bool])->u64
    ensures { result == 0 }
{ return empty::<bool,const 0>(parent); }

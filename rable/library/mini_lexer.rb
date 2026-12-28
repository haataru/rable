// Bounded runtime-byte tokenizer for the original mini compiler.
// Only the supplied prefix is source. The unused suffix is never read.
pub const EOF:u8 = 0;
pub const LET:u8 = 1;
pub const RETURN:u8 = 2;
pub const NAME:u8 = 3;
pub const NUMBER:u8 = 4;
pub const EQUAL:u8 = 5;
pub const SEMICOLON:u8 = 6;
pub const PLUS:u8 = 7;
pub const MINUS:u8 = 8;
pub const STAR:u8 = 9;
pub const BAD:u8 = 10;
pub struct Token { kind:u8, value:u8, start:u64, next:u64 }

#[verified]
#[total]
fn space(b:u8)->bool
    ensures { result == (b==32 || b==9 || b==10 || b==13) }
{ return b==32 || b==9 || b==10 || b==13; }

#[verified]
#[total]
fn digit(b:u8)->bool
    ensures { result == (b>=48 && b<=57) }
{ return b>=48 && b<=57; }

#[verified]
#[total]
fn word_start(b:u8)->bool
    ensures { result == ((b>=97 && b<=122) || (b>=65 && b<=90) || b==95) }
{ return (b>=97 && b<=122) || (b>=65 && b<=90) || b==95; }

#[verified]
#[total]
fn word_byte(b:u8)->bool
    ensures { result == ((b>=97 && b<=122) || (b>=65 && b<=90) || b==95 || (b>=48 && b<=57)) }
{ return word_start(b) || digit(b); }

#[verified]
#[total]
fn octet(src:[u64;8],i:u64)->u8
    requires { i<64 }
    ensures { result==cast::<u8>((src[i>>3] >> ((i&7)<<3))&255) }
{ return cast::<u8>((src[i>>3] >> ((i&7)<<3))&255); }
#[verified]
#[total]
fn word_octet(src:[u64;8],start:u64,end:u64,i:u64)->u8
    requires { start<end && end<=64 && i<6 }
    ensures { i>=end-start || result==cast::<u8>((src[(start+i)>>3] >> (((start+i)&7)<<3))&255) }
    ensures { i<end-start || result==0 }
{
    if i>=end-start {return 0;}
    return octet(src,start+i);
}

#[verified]
#[total]
fn word_bytes(src:[u64;8],start:u64,end:u64)->[u8;6]
    requires { start<end && end<=64 }
    ensures { forall k:u64 in 0..6 { k>=end-start || result[k]==cast::<u8>((src[(start+k)>>3] >> (((start+k)&7)<<3))&255) } }
    ensures { forall k:u64 in 0..6 { k<end-start || result[k]==0 } }
{
    let b0=word_octet(src,start,end,0);
    let b1=word_octet(src,start,end,1);
    let b2=word_octet(src,start,end,2);
    let b3=word_octet(src,start,end,3);
    let b4=word_octet(src,start,end,4);
    let b5=word_octet(src,start,end,5);
    return [b0,b1,b2,b3,b4,b5];
}
#[verified]
#[total]
fn classify_word(b:[u8;6],length:u64)->u8
    ensures { result==LET || result==RETURN || result==NAME || result==BAD }
    ensures { (result==NAME)==(length==1 && b[0]>=97 && b[0]<=100) }
    ensures { (result==LET)==(length==3 && b[0]==108 && b[1]==101 && b[2]==116) }
    ensures { (result==RETURN)==(length==6 && b[0]==114 && b[1]==101 && b[2]==116 && b[3]==117 && b[4]==114 && b[5]==110) }
{
    if length==1 && b[0]>=97 && b[0]<=100 {return NAME;}
    if length==3 && b[0]==108 && b[1]==101 && b[2]==116 {return LET;}
    if length==6 && b[0]==114 && b[1]==101 && b[2]==116 && b[3]==117 && b[4]==114 && b[5]==110 {return RETURN;}
    return BAD;
}

#[verified]
#[total]
fn finish_word(b:[u8;6],start:u64,end:u64)->Token
    requires { start<end && end<=64 }
    ensures { result.start==start && result.next==end }
    ensures { result.kind==LET || result.kind==RETURN || result.kind==NAME || result.kind==BAD }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.value==0 }
    ensures { (result.kind==NAME)==(end-start==1 && b[0]>=97 && b[0]<=100) }
    ensures { (result.kind==LET)==(end-start==3 && b[0]==108 && b[1]==101 && b[2]==116) }
    ensures { (result.kind==RETURN)==(end-start==6 && b[0]==114 && b[1]==101 && b[2]==116 && b[3]==117 && b[4]==114 && b[5]==110) }
{
    let kind=classify_word(b,end-start);
    if kind==NAME {return new Token{kind,value:b[0],start,next:end};}
    return new Token{kind,value:0,start,next:end};
}

#[verified]
#[total]
fn recognized_word(src:[u64;8],start:u64,end:u64)->Token
    requires { start<end && end<=64 }
    ensures { result.start==start && result.next==end }
    ensures { result.kind==LET || result.kind==RETURN || result.kind==NAME || result.kind==BAD }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.value==0 }
{
    return finish_word(word_bytes(src,start,end),start,end);
}
// The exact whitespace rule is verified on ordinary bounded byte arrays.
// Packed decoding and scan are separate contracts, avoiding a quantified
// dynamic bitvector-array index inside the scanner loop.
#[verified]
#[total]
fn word_lanes(w:u64)->[u8;8]
    ensures { result[0]==cast::<u8>(w&255) }
    ensures { result[1]==cast::<u8>((w>>8)&255) }
    ensures { result[2]==cast::<u8>((w>>16)&255) }
    ensures { result[3]==cast::<u8>((w>>24)&255) }
    ensures { result[4]==cast::<u8>((w>>32)&255) }
    ensures { result[5]==cast::<u8>((w>>40)&255) }
    ensures { result[6]==cast::<u8>((w>>48)&255) }
    ensures { result[7]==cast::<u8>((w>>56)&255) }
{
    return [cast::<u8>(w&255),cast::<u8>((w>>8)&255),cast::<u8>((w>>16)&255),cast::<u8>((w>>24)&255),
            cast::<u8>((w>>32)&255),cast::<u8>((w>>40)&255),cast::<u8>((w>>48)&255),cast::<u8>((w>>56)&255)];
}

#[verified]
#[total]
fn skip_chunk(b:[u8;8],lo:u64,hi:u64)->u64
    requires { lo<=hi && hi<=8 }
    ensures { lo<=result && result<=hi }
    ensures { forall k:u64 in 0..8 { k<lo || k>=result || b[k]==32 || b[k]==9 || b[k]==10 || b[k]==13 } }
    ensures { result==hi || !(b[result]==32 || b[result]==9 || b[result]==10 || b[result]==13) }
{
    let mut at:u64=lo;
    while at<hi
        invariant { lo<=at && at<=hi }
        invariant { forall k:u64 in 0..8 { k<lo || k>=at || b[k]==32 || b[k]==9 || b[k]==10 || b[k]==13 } }
        decreases { hi-at }
    {
        if !space(b[at]) {return at;}
        at=at+1;
    }
    return at;
}

#[verified]
#[total]
fn skip_word(w:u64,lo:u64,hi:u64)->u64
    requires { lo<=hi && hi<=8 }
    ensures { lo<=result && result<=hi }
{
    return skip_chunk(word_lanes(w),lo,hi);
}

#[verified]
#[total]
fn skip_spaces(src:[u64;8],used:u64,cursor:u64)->u64
    requires { cursor<=used && used<=64 }
    ensures { cursor<=result && result<=used }
{
    let mut at:u64=cursor;
    let mut i:u64=0;
    while i<8
        invariant { i<=8 && cursor<=at && at<=used && at>=i*8 }
        decreases { 8-i }
    {
        if at==used {return at;}
        let base:u64=i*8;
        if at<base+8 {
            let lo:u64=at-base;
            let mut hi:u64=8;
            if used-base<8 {hi=used-base;}
            let end=skip_word(src[i],lo,hi);
            at=base+end;
            if end<hi || at==used {return at;}
        }
        i=i+1;
    }
    return at;
}
#[verified]
#[total]
fn number(src:[u64;8],used:u64,start:u64)->Token
    requires { start<used && used<=64 }
    ensures { result.start==start && start<result.next && result.next<=used }
    ensures { result.kind==NUMBER || result.kind==BAD }
    ensures { result.kind!=BAD || result.value==0 }
    ensures { result.kind!=NUMBER || result.next-start<=3 }
{
    let mut at:u64=start;
    let mut magnitude:u64=0;
    while at<used
        invariant { start<=at && at<=used && magnitude<=255 && at-start<=3 }
        decreases { used-at }
    {
        let c=octet(src,at);
        if !digit(c) {break;}
        if at-start==3 { return new Token {kind:BAD,value:0,start,next:at+1}; }
        let n:u64=magnitude*10+cast::<u64>(c)-48;
        if n>255 { return new Token {kind:BAD,value:0,start,next:at+1}; }
        magnitude=n;
        at=at+1;
    }
    if at==start {return new Token {kind:BAD,value:0,start,next:start+1};}
    return new Token {kind:NUMBER,value:cast::<u8>(magnitude),start,next:at};
}

#[verified]
#[total]
fn name_word(src:[u64;8],used:u64,start:u64)->Token
    requires { start<used && used<=64 }
    ensures { result.start==start && start<result.next && result.next<=used }
    ensures { result.kind==LET || result.kind==RETURN || result.kind==NAME || result.kind==BAD }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.value==0 }
{
    let mut at:u64=start+1;
    while at<used
        invariant { start<at && at<=used }
        decreases { used-at }
    {
        if !word_byte(octet(src,at)) {break;}
        at=at+1;
    }
    return recognized_word(src,start,at);
}

// Dispatch receives the already decoded octet. Its proof need not carry
// packed-index bitvector constraints through the token grammar branches.
#[verified]
#[total]
fn dispatch(src:[u64;8],used:u64,start:u64,b:u8)->Token
    requires { start<used && used<=64 }
    ensures { result.start==start && start<result.next && result.next<=used }
    ensures { result.kind>EOF && result.kind<=BAD }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.kind==NUMBER || result.value==0 }
{
    if b==61 { return new Token {kind:EQUAL,value:0,start,next:start+1}; }
    if b==59 { return new Token {kind:SEMICOLON,value:0,start,next:start+1}; }
    if b==43 { return new Token {kind:PLUS,value:0,start,next:start+1}; }
    if b==45 { return new Token {kind:MINUS,value:0,start,next:start+1}; }
    if b==42 { return new Token {kind:STAR,value:0,start,next:start+1}; }
    if digit(b) {return number(src,used,start);}
    if word_start(b) {return name_word(src,used,start);}
    return new Token {kind:BAD,value:0,start,next:start+1};
}

#[verified]
#[total]
pub fn lex(src:[u64;8],used:u64,cursor:u64)->Token
    requires { cursor<=used && used<=64 }
    ensures { cursor<=result.start && result.start<=result.next && result.next<=used }
    ensures { result.kind<=BAD && (result.kind==EOF || result.start<result.next) }
    ensures { (result.kind==EOF) == (result.start==used) }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.kind==NUMBER || result.value==0 }
{
    let start=skip_spaces(src,used,cursor);
    if start==used {return new Token{kind:EOF,value:0,start,next:start};}
    return dispatch(src,used,start,octet(src,start));
}
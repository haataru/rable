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
fn word_bytes(src:[u64;8],start:u64,end:u64)->[u8;6]
    requires { start<end && end<=64 }
    ensures { result[0]==cast::<u8>((src[start>>3] >> ((start&7)<<3))&255) }
    ensures { end-start<2 || result[1]==cast::<u8>((src[(start+1)>>3] >> (((start+1)&7)<<3))&255) }
    ensures { end-start<3 || result[2]==cast::<u8>((src[(start+2)>>3] >> (((start+2)&7)<<3))&255) }
    ensures { end-start<4 || result[3]==cast::<u8>((src[(start+3)>>3] >> (((start+3)&7)<<3))&255) }
    ensures { end-start<5 || result[4]==cast::<u8>((src[(start+4)>>3] >> (((start+4)&7)<<3))&255) }
    ensures { end-start<6 || result[5]==cast::<u8>((src[(start+5)>>3] >> (((start+5)&7)<<3))&255) }
    ensures { forall k:u64 in 0..6 { k<end-start || result[k]==0 } }
{
    let mut b:[u8;6]=[0,0,0,0,0,0];
    b[0]=octet(src,start);
    if end-start>=2 {b[1]=octet(src,start+1);}
    if end-start>=3 {b[2]=octet(src,start+2);}
    if end-start>=4 {b[3]=octet(src,start+3);}
    if end-start>=5 {b[4]=octet(src,start+4);}
    if end-start>=6 {b[5]=octet(src,start+5);}
    return b;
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
fn recognized_word(src:[u64;8],start:u64,end:u64)->Token
    requires { start<end && end<=64 }
    ensures { result.start==start && result.next==end }
    ensures { result.kind==LET || result.kind==RETURN || result.kind==NAME || result.kind==BAD }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.value==0 }
{
    let b=word_bytes(src,start,end);
    let kind=classify_word(b,end-start);
    if kind==NAME {return new Token{kind,value:b[0],start,next:end};}
    return new Token{kind,value:0,start,next:end};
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
    ensures { forall k:u64 in 0..64 { k<cursor || k>=result.start || cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)==32 || (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)>=9 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)<=13) } }
    ensures { forall k:u64 in 0..64 { k<cursor || k>=result.start || (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=11 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=12) } }
{
    let mut at:u64=cursor;
    while at<used
        invariant { cursor<=at && at<=used }
        invariant { forall k:u64 in 0..64 { k<cursor || k>=at || cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)==32 || (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)>=9 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)<=13) } }
        invariant { forall k:u64 in 0..64 { k<cursor || k>=at || (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=11 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=12) } }
        decreases { used-at }
    {
        if !space(octet(src,at)) { break; }
        at=at+1;
    }
    let start:u64=at;
    if at==used { return new Token {kind:EOF,value:0,start,next:start}; }
    let b:u8=octet(src,at);
    if b==61 { return new Token {kind:EQUAL,value:0,start,next:at+1}; }
    if b==59 { return new Token {kind:SEMICOLON,value:0,start,next:at+1}; }
    if b==43 { return new Token {kind:PLUS,value:0,start,next:at+1}; }
    if b==45 { return new Token {kind:MINUS,value:0,start,next:at+1}; }
    if b==42 { return new Token {kind:STAR,value:0,start,next:at+1}; }
    if digit(b) {
        let mut magnitude:u64=0;
        while at<used
            invariant { start<=at && at<=used && magnitude<=255 && at-start<=3 }
            decreases { used-at }
        {
            if !digit(octet(src,at)) { break; }
            if at-start==3 { return new Token {kind:BAD,value:0,start,next:at+1}; }
            let n:u64=magnitude*10+cast::<u64>(octet(src,at))-48;
            if n>255 { return new Token {kind:BAD,value:0,start,next:at+1}; }
            magnitude=n;
            at=at+1;
        }
        // The first byte was a digit; the defensive guard preserves totality
        // without relying on an implicit loop-entry assertion.
        if at==start { return new Token {kind:BAD,value:0,start,next:start+1}; }
        return new Token {kind:NUMBER,value:cast::<u8>(magnitude),start,next:at};
    }
    if word_start(b) {
        at=at+1;
        while at<used
            invariant { start<at && at<=used }
            decreases { used-at }
        {
            if !word_byte(octet(src,at)) { break; }
            at=at+1;
        }
        return recognized_word(src,start,at);
    }
    return new Token {kind:BAD,value:0,start,next:at+1};
}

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
#[verified]
#[total]
pub fn lex(src:[u64;8],used:u64,cursor:u64)->Token
    requires { cursor<=used && used<=64 }
    ensures { cursor<=result.start && result.start<=result.next && result.next<=used }
    ensures { result.kind<=BAD && (result.kind==EOF || result.start<result.next) }
    ensures { (result.kind==EOF) == (result.start==used) }
    ensures { result.kind!=NAME || (result.value>=97 && result.value<=100) }
    ensures { result.kind==NAME || result.kind==NUMBER || result.value==0 }
    ensures { forall k:u64 in 0..64 { k<cursor || k>=result.start || ((k>>3)<8 && ((k&7)<<3)<64 && (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)==32 || (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)>=9 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)<=13))) } }
    ensures { forall k:u64 in 0..64 { k<cursor || k>=result.start || ((k>>3)<8 && ((k&7)<<3)<64 && ((cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=11 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=12))) } }
{
    let mut at:u64=cursor;
    while at<used
        invariant { cursor<=at && at<=used }
        invariant { forall k:u64 in 0..64 { k<cursor || k>=at || ((k>>3)<8 && ((k&7)<<3)<64 && (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)==32 || (cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)>=9 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)<=13))) } }
        invariant { forall k:u64 in 0..64 { k<cursor || k>=at || ((k>>3)<8 && ((k&7)<<3)<64 && ((cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=11 && cast::<u8>((src[k>>3] >> ((k&7)<<3))&255)!=12))) } }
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

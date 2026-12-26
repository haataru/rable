use crate::outcome::Option;

// Two successive readings strictly outside the same limit qualify as a sustained
// excursion. Index refers to the first reading of the pair; input stays in time order.
pub struct Excursion { first:u64, above:bool }

#[verified]
#[total]
pub fn first_excursion(readings:[i16;4], used:u64, low:i16, high:i16) -> Option<Excursion>
    requires { used <= 4 && low <= high }
    ensures { !is_variant(result,Option::<Excursion>::Some) ||
        payload(result,Option::<Excursion>::Some,0).first + 1 < used }
    ensures { forall k:u64 in 0..3 {
        k + 1 >= used ||
        (is_variant(result,Option::<Excursion>::Some) &&
         k >= payload(result,Option::<Excursion>::Some,0).first) ||
        !((readings[k] < low && readings[k+1] < low) ||
          (readings[k] > high && readings[k+1] > high))
    } }
    ensures { forall k:u64 in 0..3 {
        !is_variant(result,Option::<Excursion>::Some) ||
        k != payload(result,Option::<Excursion>::Some,0).first ||
        ((payload(result,Option::<Excursion>::Some,0).above && readings[k] > high && readings[k+1] > high) ||
         (!payload(result,Option::<Excursion>::Some,0).above && readings[k] < low && readings[k+1] < low))
    } }
{
    let mut i:u64 = 0;
    while i + 1 < used
        invariant { i <= 3 }
        invariant { forall k:u64 in 0..3 { k >= i ||
            !((readings[k] < low && readings[k+1] < low) ||
              (readings[k] > high && readings[k+1] > high)) } }
        decreases { 4-i }
    {
        if readings[i] < low && readings[i+1] < low {
            return Option::<Excursion>::Some(new Excursion { first:i, above:false });
        }
        if readings[i] > high && readings[i+1] > high {
            return Option::<Excursion>::Some(new Excursion { first:i, above:true });
        }
        i = i+1;
    }
    return Option::<Excursion>::None;
}

// A checked header can be reused with several equally sized sample buffers.
// The ready payload preserves the inputs; the two errors carry diagnostic data.
pub struct BatchHeader { used:u64, low:i16, high:i16 }
pub enum HeaderCheck { Ready(BatchHeader), TooManySamples(u64), InvertedLimits(i16,i16) }

#[verified]
#[total]
pub fn check_header(used:u64, low:i16, high:i16) -> HeaderCheck
    ensures { is_variant(result,HeaderCheck::TooManySamples) == (used > 4) }
    ensures { is_variant(result,HeaderCheck::InvertedLimits) == (used <= 4 && low > high) }
    ensures { is_variant(result,HeaderCheck::Ready) == (used <= 4 && low <= high) }
    ensures { !is_variant(result,HeaderCheck::TooManySamples) ||
        payload(result,HeaderCheck::TooManySamples,0) == used }
    ensures { !is_variant(result,HeaderCheck::InvertedLimits) ||
        (payload(result,HeaderCheck::InvertedLimits,0) == low &&
         payload(result,HeaderCheck::InvertedLimits,1) == high) }
    ensures { !is_variant(result,HeaderCheck::Ready) ||
        (payload(result,HeaderCheck::Ready,0).used == used &&
         payload(result,HeaderCheck::Ready,0).low == low &&
         payload(result,HeaderCheck::Ready,0).high == high) }
{
    if used > 4 { return HeaderCheck::TooManySamples(used); }
    if low > high { return HeaderCheck::InvertedLimits(low,high); }
    return HeaderCheck::Ready(new BatchHeader { used:used, low:low, high:high });
}

// External callers can pass an invalid sample count or calibration without
// having to discharge a precondition. Do not confuse these with "no alarm".
pub enum Assessment { InvalidCount, InvertedBand, Clear, Alarm(Excursion) }

#[verified]
#[total]
pub fn assess(readings:[i16;4], used:u64, low:i16, high:i16) -> Assessment
    ensures { is_variant(result,Assessment::InvalidCount) == (used > 4) }
    ensures { is_variant(result,Assessment::InvertedBand) == (used <= 4 && low > high) }
    ensures { !is_variant(result,Assessment::Alarm) ||
              payload(result,Assessment::Alarm,0).first + 1 < used &&
              payload(result,Assessment::Alarm,0).first < 3 }
    ensures { is_variant(result,Assessment::Clear) ==
        (used <= 4 && low <= high &&
         forall k:u64 in 0..3 {
            k + 1 >= used ||
            !((readings[k] < low && readings[k+1] < low) ||
              (readings[k] > high && readings[k+1] > high))
         }) }
    ensures { forall k:u64 in 0..3 {
        !is_variant(result,Assessment::Alarm) ||
        k >= payload(result,Assessment::Alarm,0).first ||
        !((readings[k] < low && readings[k+1] < low) ||
          (readings[k] > high && readings[k+1] > high))
    } }
    ensures { forall k:u64 in 0..3 {
        !is_variant(result,Assessment::Alarm) ||
        k != payload(result,Assessment::Alarm,0).first ||
        ((payload(result,Assessment::Alarm,0).above && readings[k] > high && readings[k+1] > high) ||
         (!payload(result,Assessment::Alarm,0).above && readings[k] < low && readings[k+1] < low))
    } }
{
    if used > 4 { return Assessment::InvalidCount; }
    if low > high { return Assessment::InvertedBand; }
    let alarm = first_excursion(readings,used,low,high);
    match alarm {
        Option::<Excursion>::None => { return Assessment::Clear; },
        Option::<Excursion>::Some(a) => { return Assessment::Alarm(a); },
    }
}

// Compact native process protocol; every valid result fits in the Linux exit byte.
#[verified]
#[total]
pub fn status(readings:[i16;4], used:u64, low:i16, high:i16) -> u64
    ensures { result <= 8 }
    ensures { (result == 7) == (used > 4) }
    ensures { (result == 8) == (used <= 4 && low > high) }
    ensures { (result == 0) ==
        (used <= 4 && low <= high &&
         forall k:u64 in 0..3 {
            k + 1 >= used ||
            !((readings[k] < low && readings[k+1] < low) ||
              (readings[k] > high && readings[k+1] > high))
         }) }
    ensures { exists k:u64 in 0..3 {
        result == 0 || result == 7 || result == 8 ||
        (k + 1 < used &&
         ((result == 2*k+1 && readings[k] < low && readings[k+1] < low) ||
          (result == 2*k+2 && readings[k] > high && readings[k+1] > high)) &&
         forall j:u64 in 0..3 {
             j >= k ||
             !((readings[j] < low && readings[j+1] < low) ||
               (readings[j] > high && readings[j+1] > high))
         })
    } }
{
    let res = assess(readings,used,low,high);
    match res {
        Assessment::InvalidCount => { return 7; },
        Assessment::InvertedBand => { return 8; },
        Assessment::Clear => { return 0; },
        Assessment::Alarm(a) => {
            if a.above { return 2*a.first+2; }
            return 2*a.first+1;
        },
    }
}

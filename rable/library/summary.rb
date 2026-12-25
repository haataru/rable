// Mergeable summaries of nonnegative observations.
// A failed merge returns its unchanged left summary.
pub struct Summary { count:u64, sum:u64, minimum:u64, maximum:u64 }
pub struct Merge { accepted:bool, state:Summary }

#[verified]
#[total]
pub fn empty() -> Summary
    ensures { result.count == 0 && result.sum == 0 && result.minimum == 0 && result.maximum == 0 }
{
    return new Summary { count:0, sum:0, minimum:0, maximum:0 };
}

#[verified]
#[total]
pub fn one(value:u64) -> Summary
    ensures { result.count == 1 && result.sum == value && result.minimum == value && result.maximum == value }
{
    return new Summary { count:1, sum:value, minimum:value, maximum:value };
}

#[verified]
#[total]
pub fn merge(left:Summary, right:Summary) -> Merge
    requires { left.minimum <= left.maximum && left.maximum <= left.sum }
    requires { right.minimum <= right.maximum && right.maximum <= right.sum }
    requires { left.count > 0 || left.sum == 0 }
    requires { right.count > 0 || right.sum == 0 }
    ensures { result.accepted ==
              (old(left).count + old(right).count <= 18446744073709551615 &&
               old(left).sum + old(right).sum <= 18446744073709551615) }
    ensures { result.accepted || (result.state.count == old(left).count && result.state.sum == old(left).sum &&
              result.state.minimum == old(left).minimum && result.state.maximum == old(left).maximum) }
    ensures { !result.accepted || (result.state.count == old(left).count + old(right).count &&
              result.state.sum == old(left).sum + old(right).sum) }
    ensures { !result.accepted || old(left).count != 0 ||
              (result.state.minimum == old(right).minimum && result.state.maximum == old(right).maximum) }
    ensures { !result.accepted || old(right).count != 0 ||
              (result.state.minimum == old(left).minimum && result.state.maximum == old(left).maximum) }
    ensures { !result.accepted || old(left).count == 0 || old(right).count == 0 ||
              (result.state.minimum <= old(left).minimum && result.state.minimum <= old(right).minimum &&
               (result.state.minimum == old(left).minimum || result.state.minimum == old(right).minimum) &&
               result.state.maximum >= old(left).maximum && result.state.maximum >= old(right).maximum &&
               (result.state.maximum == old(left).maximum || result.state.maximum == old(right).maximum)) }
    ensures { result.state.minimum <= result.state.maximum && result.state.maximum <= result.state.sum }
    ensures { result.state.count > 0 || result.state.sum == 0 }
{
    if right.count > 18446744073709551615 - left.count ||
       right.sum > 18446744073709551615 - left.sum {
        return new Merge { accepted:false, state:left };
    }
    if left.count == 0 { return new Merge { accepted:true, state:right }; }
    if right.count == 0 { return new Merge { accepted:true, state:left }; }
    let mut minimum:u64 = left.minimum;
    if right.minimum < minimum { minimum = right.minimum; }
    let mut maximum:u64 = left.maximum;
    if right.maximum > maximum { maximum = right.maximum; }
    let state = new Summary { count:left.count + right.count, sum:left.sum + right.sum,
                              minimum:minimum, maximum:maximum };
    return new Merge { accepted:true, state:state };
}

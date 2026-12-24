enum Mode{Take,Stop}

#[verified]
fn main()->u64 ensures {result==42} {
    let mut sum:u64=0;
    for i:u64 in 0..3 invariant{sum==14*i} {
        for j:u64 in 0..4
            invariant{j<=1 && ((j==0 && sum==14*i)||(j==1 && sum==14*(i+1)))}
        {
            let mut action:Mode=Mode::Stop;
            if j==0 {action=Mode::Take;}
            match action {
                Mode::Take=>{sum=sum+14;continue;},
                Mode::Stop=>{break;},
            }
        }
        if i==1 {continue;}
        assert(sum==14*(i+1));
    }
    return sum;
}

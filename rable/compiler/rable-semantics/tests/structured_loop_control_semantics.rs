use rable_mir::Program;
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::parse;
fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn check(p: &Program, f: &str, args: &[Value], expected: Value) {
    assert_eq!(execute(p, f, args, 50_000), Outcome::Returned(expected));
}
fn trap(p: &Program, f: &str, args: &[Value], expected: &str) {
    match execute(p, f, args, 50_000) {
        Outcome::Trapped(s) => assert!(s.contains(expected), "{s:?}, wanted {expected:?}"),
        actual => panic!("{actual:?}, wanted {expected:?}"),
    }
}
fn array(xs: impl IntoIterator<Item = u64>) -> Value {
    Value::Array(xs.into_iter().map(Value::U64).collect())
}
fn canonical(p: &Program) -> Program {
    let bytes = rable_mir::encode_program(p).unwrap();
    let decoded = rable_mir::decode_program(&bytes).unwrap();
    assert_eq!(&decoded, p);
    assert_eq!(rable_mir::encode_program(&decoded).unwrap(), bytes);
    decoded
}

const CONTROLS: &str = r#"
#[total] fn range(start:u64,end:u64,skip:u64,stop:u64)->[u64;3]
{
    let mut last:u64=start;
    let mut visited:u64=0;
    let mut accepted:u64=0;
    for i:u64 in start..end
        invariant{i>=start && i<=end}
    {
        last=i;
        visited=visited+1;
        if i==stop{break;}
        if i==skip{continue;}
        accepted=accepted+1;
    }
    return [last,visited,accepted];
}
#[total] fn explicit(start:u64,end:u64,skip:u64,stop:u64)->[u64;3]
{
    let mut last:u64=start;
    let mut visited:u64=0;
    let mut accepted:u64=0;
    if start<=end{
        let mut i:u64=start;
        while i<end invariant{i>=start && i<=end} decreases{end-i}
        {
            last=i;visited=visited+1;
            if i==stop{break;}
            if i==skip{i=i+1;continue;}
            accepted=accepted+1;
            i=i+1;
        }
    }
    return [last,visited,accepted];
}
"#;
#[test]
fn for_and_while_break_continue_match_independent_half_open_reference_at_max_boundary() {
    let p = source(CONTROLS);
    let decoded = canonical(&p);
    for domain in [
        vec![0, 1, 2, 3, 4],
        vec![
            u64::MAX - 4,
            u64::MAX - 3,
            u64::MAX - 2,
            u64::MAX - 1,
            u64::MAX,
        ],
    ] {
        for &start in &domain {
            for &end in &domain {
                for &skip in &domain {
                    for &stop in &domain {
                        let mut last = start;
                        let mut visited = 0;
                        let mut accepted = 0;
                        for i in start..end {
                            last = i;
                            visited += 1;
                            if i == stop {
                                break;
                            }
                            if i == skip {
                                continue;
                            }
                            accepted += 1;
                        }
                        let expected = array([last, visited, accepted]);
                        let args = [
                            Value::U64(start),
                            Value::U64(end),
                            Value::U64(skip),
                            Value::U64(stop),
                        ];
                        for p in [&p, &decoded] {
                            check(p, "range", &args, expected.clone());
                            check(p, "explicit", &args, expected.clone());
                        }
                    }
                }
            }
        }
    }
    // Last valid iteration continues to MAX without incrementing beyond it.
    check(
        &p,
        "range",
        &[
            Value::U64(u64::MAX - 1),
            Value::U64(u64::MAX),
            Value::U64(u64::MAX - 1),
            Value::U64(0),
        ],
        array([u64::MAX - 1, 1, 0]),
    );
    // Break exits using the already observed state.
    check(
        &p,
        "range",
        &[
            Value::U64(u64::MAX - 1),
            Value::U64(u64::MAX),
            Value::U64(0),
            Value::U64(u64::MAX - 1),
        ],
        array([u64::MAX - 1, 1, 0]),
    );
}

#[test]
fn nearest_nested_loop_control_and_outer_state_matches_independent_math() {
    let p = source(
        r#"
#[total] fn nested(n:u64,skip:u64,stop:u64)->[u64;3]
    requires{n<=6}
{
    let mut outers:u64=0;
    let mut inner_hits:u64=0;
    let mut tails:u64=0;
    for outer:u64 in 0..n invariant{outer<=n}{
        if outer==skip{continue;}
        outers=outers+1;
        let mut inner:u64=0;
        while inner<n invariant{inner<=n} decreases{n-inner}{
            let value:u64=inner;inner=inner+1;
            if value==stop{break;}
            if value==skip{continue;}
            inner_hits=inner_hits+1;
        }
        tails=tails+1;
    }
    return [outers,inner_hits,tails];
}
#[total] fn reversed_nesting(n:u64,skip:u64,stop:u64)->[u64;3]
    requires{n<=6}
{
    let mut outers:u64=0;
    let mut inner_hits:u64=0;
    let mut tails:u64=0;
    let mut outer:u64=0;
    while outer<n invariant{outer<=n} decreases{n-outer}{
        let value:u64=outer;outer=outer+1;
        if value==skip{continue;}
        outers=outers+1;
        for inner:u64 in 0..n invariant{inner<=n}{
            if inner==stop{break;}
            if inner==skip{continue;}
            inner_hits=inner_hits+1;
        }
        tails=tails+1;
    }
    return [outers,inner_hits,tails];
}
"#,
    );
    let decoded = canonical(&p);
    for n in 0..=6 {
        for skip in 0..=6 {
            for stop in 0..=6 {
                let mut outers = 0;
                let mut inner_hits = 0;
                let mut tails = 0;
                for outer in 0..n {
                    if outer == skip {
                        continue;
                    }
                    outers += 1;
                    for inner in 0..n {
                        if inner == stop {
                            break;
                        }
                        if inner == skip {
                            continue;
                        }
                        inner_hits += 1;
                    }
                    tails += 1;
                }
                let args = [Value::U64(n), Value::U64(skip), Value::U64(stop)];
                let expected = array([outers, inner_hits, tails]);
                for p in [&p, &decoded] {
                    check(p, "nested", &args, expected.clone());
                    check(p, "reversed_nesting", &args, expected.clone());
                }
            }
        }
    }
}

#[test]
fn break_preserves_changed_state_but_continue_reenters_header_invariant() {
    let p = source(
        r#"
#[total] fn break_range()->u64{
    let mut state:u64=0;
    for i:u64 in 0..3 invariant{state==0}{state=42;break;}
    return state;
}
#[total] fn break_while()->u64{
    let mut state:u64=0;
    while state==0 invariant{state==0} decreases{1}{state=42;break;}
    return state;
}
#[total] fn continue_range(start:u64,end:u64)->u64
    requires{start<end}
{
    let mut state:u64=0;
    for i:u64 in start..end invariant{state==0}{state=42;continue;}
    return state;
}
#[total] fn continue_while()->u64{
    let mut i:u64=0;let mut state:u64=0;
    while i<1 invariant{state==0} decreases{1-i}{
        i=i+1;state=42;continue;
    }
    return state;
}
"#,
    );
    let decoded = canonical(&p);
    for p in [&p, &decoded] {
        check(p, "break_range", &[], Value::U64(42));
        check(p, "break_while", &[], Value::U64(42));
        trap(
            p,
            "continue_range",
            &[Value::U64(0), Value::U64(1)],
            "loop invariant false",
        );
        trap(
            p,
            "continue_range",
            &[Value::U64(u64::MAX - 1), Value::U64(u64::MAX)],
            "loop invariant false",
        );
        trap(p, "continue_while", &[], "loop invariant false");
    }
}
#[test]
fn early_break_and_continue_release_only_body_lexical_loans() {
    let p = source(
        r#"
#[total] fn range()->[u64;3]{
    let mut a:[u64;3]=[0,0,0];
    for i:u64 in 0..3 invariant{i<=3}{
        if i==0{
            let s=&mut a[0..1];
            s[0]=7;
            continue;
        }
        let s=&mut a[1..2];
        s[0]=11;
        break;
    }
    a[2]=42;
    return a;
}
#[total] fn explicit()->[u64;3]{
    let mut a:[u64;3]=[0,0,0];let mut i:u64=0;
    while i<3 invariant{i<=3} decreases{3-i}{
        if i==0{
            let r=&mut a[0..1];r[0]=7;i=i+1;continue;
        }
        let r=&mut a[1..2];r[0]=11;break;
    }
    a[2]=42;
    return a;
}
"#,
    );
    let expected = array([7, 11, 42]);
    for p in [&p, &canonical(&p)] {
        check(p, "range", &[], expected.clone());
        check(p, "explicit", &[], expected.clone());
    }
}

#[test]
fn effectful_endpoints_evaluated_once_in_left_to_right_order_despite_abrupt_body() {
    let p = source(
        r#"
#[total] fn begin(r:&mut [u64;3],n:u64)->u64
    requires{(*r)[0]==0 && (*r)[1]==0}
    ensures{(*r)[0]==1 && (*r)[1]==0 && (*r)[2]==old(*r)[2] && result==n}
{(*r)[0]=1;return n;}
#[total] fn finish(r:&mut [u64;3],n:u64)->u64
    requires{(*r)[0]==1 && (*r)[1]==0}
    ensures{(*r)[0]==1 && (*r)[1]==2 && (*r)[2]==old(*r)[2] && result==n}
{(*r)[1]=2;return n;}
#[total] fn run(start:u64,end:u64,skip:u64,stop:u64)->[u64;3]{
    let mut a:[u64;3]=[0,0,0];
    for i:u64 in begin(&mut a,start)..finish(&mut a,end)
        invariant{a[0]==1 && a[1]==2}
    {
        if i==stop{break;}
        if i==skip{continue;}
        a[2]=a[2]+1;
    }
    return a;
}
"#,
    );
    let decoded = canonical(&p);
    for (start, end, skip, stop) in [
        (0, 3, 0, 2),
        (0, 3, 7, 0),
        (7, 6, 0, 0),
        (7, 7, 0, 0),
        (u64::MAX - 2, u64::MAX, u64::MAX - 2, u64::MAX - 1),
        (u64::MAX - 1, u64::MAX, u64::MAX - 1, 0),
    ] {
        let count = (start..end)
            .take_while(|i| *i != stop)
            .filter(|i| *i != skip)
            .count() as u64;
        let args = [
            Value::U64(start),
            Value::U64(end),
            Value::U64(skip),
            Value::U64(stop),
        ];
        check(&p, "run", &args, array([1, 2, count]));
        check(&decoded, "run", &args, array([1, 2, count]));
    }
}
#[test]
fn outside_loop_and_preserved_outer_loan_are_rejected() {
    for s in [
        "fn f(){break;}",
        "fn f(){continue;}",
        "fn f(){if true{break;}}",
        "fn f(){if true{continue;}}",
        "fn f(){while false{break;}continue;}",
        "fn f(){for i:u64 in 0..1{continue;}break;}",
        "fn f()->u64{for i:u64 in 0..1{break;}return i;}",
        // Outer lexical loan survives abrupt exit of the inner loop.
        "fn f(){let mut a:[u64;2]=[0,0];let s=&mut a[0..1];for i:u64 in 0..1{break;}a[0]=1;}",
        "fn f(){let mut a:[u64;2]=[0,0];let s=&mut a[0..1];for i:u64 in 0..1{continue;}a[0]=1;}",
    ] {
        let ast = parse(s).unwrap_or_else(|e| panic!("negative fixture syntax: {e:?}"));
        assert!(
            rable_mir::lower(&ast).is_err(),
            "unexpected admitted source {s}"
        );
    }
}

#[test]
fn match_branches_transfer_control_without_falling_through_following_statements() {
    let p = source(
        r#"
enum Choice{Skip,Stop,Take}
#[total] fn choose(i:u64,skip:u64,stop:u64)->Choice{
    if i==stop{return Choice::Stop;}
    if i==skip{return Choice::Skip;}
    return Choice::Take;
}
#[total] fn run(n:u64,skip:u64,stop:u64)->[u64;2]
    requires{n<=8}
{
    let mut accepted:u64=0;let mut after:u64=0;
    for i:u64 in 0..n invariant{i<=n}{
        let c:Choice=choose(i,skip,stop);
        match c{
            Choice::Skip=>{continue;},
            Choice::Stop=>{break;},
            Choice::Take=>{accepted=accepted+1;},
        }
        after=after+1;
    }
    return [accepted,after];
}
"#,
    );
    let decoded = canonical(&p);
    for n in 0..=8 {
        for skip in 0..=8 {
            for stop in 0..=8 {
                let accepted = (0..n)
                    .take_while(|i| *i != stop)
                    .filter(|i| *i != skip)
                    .count() as u64;
                let args = [Value::U64(n), Value::U64(skip), Value::U64(stop)];
                check(&p, "run", &args, array([accepted, accepted]));
                check(&decoded, "run", &args, array([accepted, accepted]));
            }
        }
    }
}

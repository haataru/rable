use rable_mir::{ModuleUnit, Program, resolve_modules};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{parse, parse_module};

fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn compare(generic: &Program, manual: &Program, f: &str, args: &[Value], expected: Value) {
    let outcome = Outcome::Returned(expected);
    assert_eq!(execute(generic, f, args, 50_000), outcome);
    assert_eq!(execute(manual, f, args, 50_000), outcome);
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
fn canonical(p: &Program) -> Program {
    let bytes = rable_mir::encode_program(p).unwrap();
    let decoded = rable_mir::decode_program(&bytes).unwrap();
    assert_eq!(&decoded, p);
    assert_eq!(rable_mir::encode_program(&decoded).unwrap(), bytes);
    decoded
}

const RANGE: &str = r#"
#[total] fn count(start:u64,end:u64)->u64
    ensures{start<=end || result==0}
    ensures{start>end || result==end-start}
{
    let mut count:u64=0;
    for i:u64 in start..end
        invariant{i>=start && i<=end}
        invariant{count==i-start}
    {count=count+1;}
    return count;
}
#[total] fn find(start:u64,end:u64,needle:u64)->u64
    ensures{start<=needle && needle<end || result==0}
    ensures{start>needle || needle>=end || result==needle}
{
    for i:u64 in start..end invariant{i>=start && i<=end}
    {if i==needle {return i;}}
    return 0;
}
"#;
const WHILE: &str = r#"
#[total] fn count(start:u64,end:u64)->u64
    ensures{start<=end || result==0}
    ensures{start>end || result==end-start}
{
    let lower:u64=start;let upper:u64=end;
    let mut count:u64=0;
    if lower<=upper {
       let mut cursor:u64=lower;
       while cursor<upper
          invariant{cursor>=lower && cursor<=upper}
          invariant{count==cursor-lower}
          decreases{upper-cursor}
       {count=count+1;cursor=cursor+1;}
    }
    return count;
}
#[total] fn find(start:u64,end:u64,needle:u64)->u64
    ensures{start<=needle && needle<end || result==0}
    ensures{start>needle || needle>=end || result==needle}
{
    let lower:u64=start;let upper:u64=end;
    if lower<=upper {
       let mut cursor:u64=lower;
       while cursor<upper
          invariant{cursor>=lower && cursor<=upper}
          decreases{upper-cursor}
       {if cursor==needle{return cursor;}cursor=cursor+1;}
    }
    return 0;
}
"#;
#[test]
fn half_open_range_exact_counts_early_returns_and_upper_u64_boundary_match_while() {
    let range = source(RANGE);
    let while_ = source(WHILE);
    let decoded = canonical(&range);
    for domain in [
        vec![0, 1, 2, 3, 4, 5, 6, 7],
        vec![
            u64::MAX - 4,
            u64::MAX - 3,
            u64::MAX - 2,
            u64::MAX - 1,
            u64::MAX,
        ],
    ] {
        for start in domain.iter().copied() {
            for end in domain.iter().copied() {
                let args = [Value::U64(start), Value::U64(end)];
                let expected = Value::U64(end.saturating_sub(start));
                compare(&range, &while_, "count", &args, expected.clone());
                check(&decoded, "count", &args, expected);
                for needle in domain.iter().copied() {
                    let args = [Value::U64(start), Value::U64(end), Value::U64(needle)];
                    let expected = Value::U64(if start <= needle && needle < end {
                        needle
                    } else {
                        0
                    });
                    compare(&range, &while_, "find", &args, expected.clone());
                    check(&decoded, "find", &args, expected);
                }
            }
        }
    }
    // A genuinely large interval does not imply a guarantee of reference
    // execution within a deliberately tiny fuel budget; both are inconclusive.
    for p in [&range, &while_, &decoded] {
        assert_eq!(
            execute(p, "count", &[Value::U64(0), Value::U64(u64::MAX)], 10),
            Outcome::StepLimit
        );
    }
}

const HELPERS: &str = r#"
#[total] fn begin(r:&mut [u64;3])->u64
    requires{(*r)[0]==3 && (*r)[1]==0}
    ensures{result==3 && (*r)[0]==4 && (*r)[1]==0 && (*r)[2]==old(*r)[2]}
{ (*r)[0]=4;return 3; }
#[total] fn end(r:&mut [u64;3])->u64
    requires{(*r)[0]==4 && (*r)[1]==0}
    ensures{result==6 && (*r)[0]==4 && (*r)[1]==1 && (*r)[2]==old(*r)[2]}
{ (*r)[1]=1;return 6; }
"#;
#[test]
fn effectful_endpoints_are_evaluated_once_left_to_right_and_snapshotted() {
    let range = source(&format!(
        r#"
{HELPERS}
#[total] fn run()->[u64;3]
    ensures{{result[0]==0 && result[1]==1 && result[2]==12}}
{{
    let mut state:[u64;3]=[3,0,0];
    let mut total:u64=0;
    for i:u64 in begin(&mut state)..end(&mut state)
        invariant{{i>=3 && i<=6 && state[1]==1}}
    {{
        state[0]=0;
        total=total+i;
    }}
    return [state[0],state[1],total];
}}
"#
    ));
    let while_ = source(&format!(
        r#"
{HELPERS}
#[total] fn run()->[u64;3]
    ensures{{result[0]==0 && result[1]==1 && result[2]==12}}
{{
    let mut state:[u64;3]=[3,0,0];
    let lower:u64=begin(&mut state);
    let upper:u64=end(&mut state);
    let mut total:u64=0;
    if lower<=upper {{
       let mut cursor:u64=lower;
       while cursor<upper
           invariant{{cursor>=lower && cursor<=upper && state[1]==1}}
           decreases{{upper-cursor}}
       {{state[0]=0;total=total+cursor;cursor=cursor+1;}}
    }}
    return [state[0],state[1],total];
}}
"#
    ));
    let expected = Value::Array(vec![Value::U64(0), Value::U64(1), Value::U64(12)]);
    compare(&range, &while_, "run", &[], expected.clone());
    check(&canonical(&range), "run", &[], expected);
}
#[test]
fn invariant_required_even_equal_but_not_reversed_and_mutable_endpoints_are_copied() {
    let p = source(
        r#"
#[total] fn invariant_entry(start:u64,end:u64)->u64
{
    for i:u64 in start..end invariant{false} {}
    return 42;
}
#[total] fn captured(start:u64,end:u64)->u64
  requires{start<=7 && end<=7}
{
    let mut lo:u64=start;let mut hi:u64=end;
    let mut count:u64=0;
    for i:u64 in lo..hi invariant{i<=end && i>=start}
    {
      lo=7;hi=0;count=count+1;
    }
    return count;
}
"#,
    );
    let decoded = canonical(&p);
    for p in [&p, &decoded] {
        check(
            p,
            "invariant_entry",
            &[Value::U64(1), Value::U64(0)],
            Value::U64(42),
        );
        check(
            p,
            "invariant_entry",
            &[Value::U64(u64::MAX), Value::U64(u64::MAX - 1)],
            Value::U64(42),
        );
        trap(
            p,
            "invariant_entry",
            &[Value::U64(1), Value::U64(1)],
            "loop invariant false",
        );
        trap(
            p,
            "invariant_entry",
            &[Value::U64(1), Value::U64(2)],
            "loop invariant false",
        );
        trap(
            p,
            "invariant_entry",
            &[Value::U64(u64::MAX), Value::U64(u64::MAX)],
            "loop invariant false",
        );
        for start in 0u64..=7 {
            for end in 0u64..=7 {
                check(
                    p,
                    "captured",
                    &[Value::U64(start), Value::U64(end)],
                    Value::U64(end.saturating_sub(start)),
                );
            }
        }
    }
}

#[test]
fn nested_ranges_and_lexical_binders_match_manual_nested_while() {
    let range = source(
        r#"
#[total] fn run(n:u64)->u64
    requires{n<=5}
{
    let i:u64=3;
    let mut count:u64=0;
    for outer:u64 in 0..n invariant{outer<=n} {
        for inner:u64 in outer..n invariant{outer<=inner && inner<=n} {
            count=count+1;
        }
    }
    return count+i;
}
"#,
    );
    let while_ = source(
        r#"
#[total] fn run(n:u64)->u64
    requires{n<=5}
{
    let i:u64=3;
    let mut count:u64=0;
    let mut outer:u64=0;
    while outer<n invariant{outer<=n} decreases{n-outer} {
        let lower:u64=outer; let upper:u64=n;
        if lower<=upper {
            let mut inner:u64=lower;
            while inner<upper invariant{lower<=inner && inner<=upper} decreases{upper-inner} {
                count=count+1;inner=inner+1;
            }
        }
        outer=outer+1;
    }
    return count+i;
}
"#,
    );
    for n in 0..=5 {
        compare(
            &range,
            &while_,
            "run",
            &[Value::U64(n)],
            Value::U64(n * (n + 1) / 2 + 3),
        );
    }
}

fn unit(path: &[&str], text: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|n| (*n).into()).collect(),
        file: parse_module(text).unwrap(),
        offset,
    }
}
#[test]
fn range_endpoint_in_module_scope_and_loop_variable_shadowing() {
    let mut units = vec![
        unit(
            &[],
            r#"
mod lib;
use crate::lib::CAP as i;
#[total] fn run()->u64
{
    let mut count:u64=0;
    for i:u64 in i..i+2 invariant{i>=3 && i<=5} {count=count+i;}
    return count+i;
}
"#,
            0,
        ),
        unit(&["lib"], "pub const CAP:u64=3;", 4096),
    ];
    let p = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    check(&p, "run", &[], Value::U64(10)); // 3+4 then outer constant 3
    canonical(&p);
    let bytes = rable_mir::encode_program(&p).unwrap();
    units.reverse();
    let rev = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_eq!(rable_mir::encode_program(&rev).unwrap(), bytes);
}

#[test]
fn bad_counter_and_endpoint_types_mutation_and_scope_reject() {
    for s in [
        "fn f(){for i:bool in false..true{}}",
        "fn f(start:i64){for i:u64 in start..3{}}",
        "fn f(end:u8){for i:u64 in 0..end{}}",
        "fn f(){for i:u64 in -1..3{}}",
        "fn f(){for i:u64 in 0..3{i=2;}}",
        "fn f()->u64{for i:u64 in 0..3{}return i;}",
        "fn f(){for i:u64 in i..3{}}",
    ] {
        let ast = parse(s).unwrap_or_else(|e| panic!("negative fixture syntax: {e:?}"));
        assert!(
            rable_mir::lower(&ast).is_err(),
            "unexpected admitted source {s}"
        );
    }
}

#[test]
fn reversed_and_equal_effectful_ranges_execute_both_endpoints_without_body() {
    let p = source(
        r#"
#[total] fn left(r:&mut [u64;2],n:u64)->u64
    requires{(*r)[0]==0 && (*r)[1]==0}
    ensures{(*r)[0]==1 && (*r)[1]==0 && result==n}
{(*r)[0]=1;return n;}
#[total] fn right(r:&mut [u64;2],n:u64)->u64
    requires{(*r)[0]==1 && (*r)[1]==0}
    ensures{(*r)[0]==1 && (*r)[1]==2 && result==n}
{(*r)[1]=2;return n;}
#[total] fn run(start:u64,end:u64)->[u64;2]
    requires{start>=end}
    ensures{result[0]==1 && result[1]==2}
{
    let mut a:[u64;2]=[0,0];
    for i:u64 in left(&mut a,start)..right(&mut a,end)
        invariant{a[0]==1 && a[1]==2}
    {a[0]=99;}
    return a;
}
"#,
    );
    let decoded = canonical(&p);
    for p in [&p, &decoded] {
        for (start, end) in [
            (7, 6),
            (7, 7),
            (u64::MAX, u64::MAX - 1),
            (u64::MAX, u64::MAX),
        ] {
            check(
                p,
                "run",
                &[Value::U64(start), Value::U64(end)],
                Value::Array(vec![Value::U64(1), Value::U64(2)]),
            );
        }
    }
}

#[test]
fn same_named_outer_local_and_nested_range_binder_do_not_capture_endpoints() {
    let p = source(
        r#"
#[total] fn run()->u64
{
    let i:u64=3;
    let mut total:u64=0;
    for i:u64 in i..i+2 invariant{i>=3 && i<=5} {
        for i:u64 in i..i+1 invariant{i>=3 && i<=5} {
            total=total+i;
        }
        total=total+i;
    }
    return total+i;
}
"#,
    );
    // Outer local i=3 survives both range scopes. Each inner range evaluates
    // its end before introducing the same-named new binder: 3 then 4.
    check(&p, "run", &[], Value::U64(17));
    check(&canonical(&p), "run", &[], Value::U64(17));
}

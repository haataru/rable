use rable_logic::{Report, Verdict, verify};
use rable_mir::{Program, lower};

fn mir(s: &str) -> Program {
    lower(&rable_syntax::parse(s).expect("parse fixture")).expect("lower fixture")
}
fn check(s: &str) -> Report {
    verify(&mir(s))
}
fn good(s: &str) {
    let r = check(s);
    assert!(r.verified.is_some(), "{s}\n{:?}", r.findings);
}
fn fails(s: &str, verdict: Verdict) -> Report {
    let r = check(s);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == verdict),
        "{s}\n{:?}",
        r.findings
    );
    r
}

#[test]
fn integer_boundary_is_not_sampling() {
    let r = fails("fn f(x: u64) -> u64 { return x + 1; }", Verdict::Refuted);
    assert_eq!(
        r.findings.last().unwrap().counterexample,
        [("x".into(), u64::MAX.to_string())]
    );
    good(
        "fn f(x: u64) -> u64 requires {x < 18446744073709551615} ensures {result > x} { return x + 1; }",
    );
}

#[test]
fn signed_division_truncates_towards_zero() {
    good("fn f() -> i64 ensures {result == -2} {return -7 / 3;}");
    good("fn f() -> i64 ensures {result == -1} {return -7 % 3;}");
    fails("fn f(x: i64) -> i64 {return x / -1;}", Verdict::Refuted);
}

#[test]
fn concrete_false_contract_returns_exact_input() {
    let r = fails(
        "fn f(x: i64) -> i64 requires {x >= 0 && x <= 1} ensures {result <= 1} { return x+1; }",
        Verdict::Refuted,
    );
    assert_eq!(
        r.findings.last().unwrap().counterexample,
        [("x".into(), "1".into())]
    );
}
#[test]
fn path_facts_discharge_access_but_unchecked_access_is_refuted() {
    good("fn f(a: [i64;2], i: i64) -> i64 {if i >= 0 && i < 2 {return a[i];} else {return 0;}}");
    fails(
        "fn f(a: [i64;2], i: i64) -> i64 {return a[i];}",
        Verdict::Refuted,
    );
}
#[test]
fn old_uses_the_entry_value() {
    good("fn f(mut x:i64) -> i64 requires {x<100} ensures {result==old(x)+1} {x=x+1;return x;}");
}
#[test]
fn quantified_math_and_short_circuit() {
    good("fn f(x:i64)->i64 requires {x>=0} ensures {false || result == x} {return x;}");
}
#[test]
fn bounded_loop_is_inductive_not_unrolled() {
    good(
        "fn f(n:i64)->i64 requires {n>=0} ensures {result==0} {let mut x:i64=n;while x>0 invariant{x>=0} decreases{x} {x=x-1;} return x;}",
    );
    fails(
        "#[total] fn f(n:i64)->i64 requires {n>0} {let mut x:i64=n;while x>0 invariant{x>=0} decreases{x} {x=x;} return x;}",
        Verdict::Unknown,
    );
}
#[test]
fn insufficient_invariant_does_not_invent_input() {
    let r = fails(
        "fn f()->i64 ensures {result==0} {let mut x:i64=3;while x>0 invariant {true} {x=x-1;} return x;}",
        Verdict::Unknown,
    );
    assert!(r.findings.iter().all(|f| f.counterexample.is_empty()));
}
#[test]
fn contradictory_requirements_are_not_success() {
    fails(
        "fn f(x:i64)->i64 requires {x>10} requires {x<0} ensures {false} {return 0;}",
        Verdict::Unknown,
    );
}
#[test]
fn certificates_bind_exact_mir_not_only_function_names() {
    let mut orig = mir("fn f()->i64 ensures {result == 3} {return 1+2;}");
    let cert = verify(&orig).verified.unwrap();
    let copy = orig.clone();
    orig.functions[0].ensures.clear();
    assert_eq!(cert.program(), &copy);
    assert_ne!(cert.program(), &orig);
}
#[test]
fn duplicate_check_ids_and_bad_cfg_fail_closed() {
    let mut orig = mir("fn f()->i64 {return 1+2;}");
    let bb = &mut orig.functions[0].blocks[0];
    bb.statements.extend(bb.statements.clone());
    assert!(verify(&orig).verified.is_none());
    orig.functions[0].entry = usize::MAX;
    assert!(verify(&orig).verified.is_none());
}

#[test]
fn the_quantifier_domain_is_mathematical_not_machine_wrapped() {
    // The sole witness is one larger than i64::MAX, valid in the spec's Z.
    good(
        "fn f()->i64 ensures { exists k:i64 in (9223372036854775807+1)..(9223372036854775807+2) {k>9223372036854775807} } {return 0;}",
    );
    fails(
        "fn f()->i64 ensures { forall k:i64 in (9223372036854775807+1)..(9223372036854775807+2) {false} } {return 0;}",
        Verdict::Refuted,
    );
}

#[test]
fn quantified_dynamic_reads_respect_lazy_bounds_and_empty_ranges() {
    good("fn f(a:[i64;2])->i64 ensures {forall i:i64 in 0..2 {a[i]==a[i]}} {return 0;}");
    good("fn f(a:[i64;1])->i64 ensures {exists i:i64 in 0..2 {i==0 || a[i]==1}} {return 0;}");
    good("fn f(a:[i64;1])->i64 ensures {forall i:i64 in 2..1 {a[i]==1}} {return 0;}");
    fails(
        "fn f(a:[i64;1])->i64 ensures {forall i:i64 in 0..2 {a[i]==a[i]}} {return 0;}",
        Verdict::Refuted,
    );
}
#[test]
fn store_select_and_old_arrays() {
    good(
        "fn f(mut a:[i64;3],i:i64)->i64 requires {i>=0 && i<3} ensures {a[i]==55} ensures {result==55} {a[i]=55;return a[i];}",
    );
}
#[test]
fn induction_does_not_carry_obsolete_values() {
    // If the verifier forgot to havoc x, it would incorrectly prove x==7.
    // The independently replayed entry really does return 0 after seven steps.
    fails(
        "#[total] fn f()->i64 ensures {result==7} {let mut x:i64=7;while x>0 invariant{x>=0 && x<=7} decreases{x} {x=x-1;} return x;}",
        Verdict::Refuted,
    );
}
#[test]
fn absent_explicit_check_does_not_make_overflow_safe() {
    let mut p = mir("fn f(x:i64)->i64 {return x+1;}");
    for bb in &mut p.functions[0].blocks {
        bb.statements
            .retain(|s| !matches!(s, rable_mir::Statement::Check { .. }));
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert_eq!(r.findings[0].verdict, Verdict::Refuted, "{:?}", r.findings);
}

#[test]
fn trace_contains_exact_real_obligations_and_outcomes() {
    use rable_logic::{QueryOutcome, verify_with_trace};
    let p = mir(
        "fn good(x: i64)->i64 requires{x>=0 && x<10} ensures{result>x} {return x+1;} fn bad(x:i64)->i64 requires{x>=0 && x<=1} ensures{result<=1} {return x+1;}",
    );
    let baseline = verify(&p);
    let (report, trace) = verify_with_trace(&p);
    assert_eq!(report.verified.is_some(), baseline.verified.is_some());
    assert_eq!(trace.first().unwrap().id, 0);
    for (id, q) in trace.iter().enumerate() {
        assert_eq!(q.id, id);
        assert!(q.smtlib.contains("(check-sat)"));
    }
    assert!(
        trace
            .iter()
            .any(|q| q.outcome == QueryOutcome::Sat && q.obligation.starts_with("feasible:"))
    );
    assert!(trace.iter().any(|q| q.outcome == QueryOutcome::Unsat
        && q.function == "good"
        && q.obligation.starts_with("prove: ensures")));
    let witness = trace
        .iter()
        .find(|q| {
            q.outcome == QueryOutcome::Sat
                && q.function == "bad"
                && q.obligation.starts_with("prove: ensures")
        })
        .expect("failing postcondition recorded");
    assert!(witness.smtlib.contains("(assert (not"));
    assert!(witness.smtlib.contains("(get-value (v0))"));
    assert_eq!(report.findings.last().unwrap().verdict, Verdict::Refuted);
    assert_eq!(
        report.findings.last().unwrap().counterexample,
        baseline.findings.last().unwrap().counterexample
    );
    let (_, again) = verify_with_trace(&p);
    assert_eq!(trace, again);
}

#[test]
fn helper_contracts_admit_modular_calls_in_dependency_order() {
    let source = "
      fn caller(x:i64)->i64 requires{x>=0 && x<100} ensures{result==x+2} {return inc(inc(x));}
      #[total] fn inc(n:i64)->i64 requires{n<9223372036854775807} ensures{result==old(n)+1} {return n+1;}
    ";
    let (r, trace) = rable_logic::verify_with_trace(&mir(source));
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert_eq!(trace.first().unwrap().function, "inc");
    assert!(
        trace
            .iter()
            .any(|q| q.function == "caller" && q.obligation.contains("call inc requires"))
    );
}
#[test]
fn call_precondition_failure_rejects_program() {
    let r = check(
        "fn caller(x:i64)->i64 {return pos(x);} #[total] fn pos(x:i64)->i64 requires{x>0} ensures{result==x} {return x;}",
    );
    assert!(r.verified.is_none());
    assert!(r.findings.iter().any(|f| f.function == "caller"
        && f.verdict == Verdict::Refuted
        && f.obligation.contains("call pos requires")));
}
#[test]
fn rejected_callee_contracts_never_become_assumptions() {
    let r = check(
        "fn main()->i64 ensures{result==999} {return h(0);} #[total] fn h(x:i64)->i64 ensures{result==999} {return x;}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "h" && f.verdict == Verdict::Refuted)
    );
    assert!(r.findings.iter().any(|f| f.function == "main"
        && f.verdict == Verdict::Unknown
        && f.obligation.contains("was not admitted")));
}
#[test]
fn insufficient_helper_contract_does_not_invent_proof_or_counterexample() {
    let r = fails(
        "fn main()->i64 ensures{result==7} {return h(7);} #[total] fn h(x:i64)->i64 {return x;}",
        Verdict::Unknown,
    );
    assert!(r.findings.iter().all(|f| f.counterexample.is_empty()));
}
#[test]
fn call_destination_is_havoced_on_loop_backedge() {
    good(
        "#[total] fn main()->i64 ensures{result==0} {let mut x:i64=3;while x>0 invariant{x>=0 && x<=3} decreases{x} {x=dec(x);} return x;} #[total] fn dec(x:i64)->i64 requires{x>0} ensures{result==x-1} {return x-1;}",
    );
    let mut p = mir(
        "fn main()->i64 ensures{result==0} {let mut x:i64=3;while x>0 invariant{x>=0 && x<=3} decreases{x} {x=dec(x);} return x;} #[total] fn dec(x:i64)->i64 requires{x>0} ensures{result==x-1} {return x-1;}",
    );
    // Hand-built MIR: direct call into the loop variable rather than a temp.
    let f = &mut p.functions[0];
    let x = f.locals.iter().position(|l| l.name == "x").unwrap();
    let mut changed = false;
    for block in &mut f.blocks {
        let temp = block.statements.iter().find_map(|s| match s {
            rable_mir::Statement::Call { dest, .. } => Some(*dest),
            _ => None,
        });
        let Some(temp) = temp else { continue };
        for st in &mut block.statements {
            if let rable_mir::Statement::Call { dest, .. } = st {
                *dest = x;
                changed = true;
            }
        }
        // Remove the copy out of the result temporary: the call now writes x.
        block.statements.retain(|s| {
            !matches!(s,
            rable_mir::Statement::Assign{place:rable_mir::Place::Local(l),value}
                if *l==x && value.kind==rable_mir::ExprKind::Local(temp))
        });
    }
    assert!(changed);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    // If call writes are omitted from the loop havoc set, the solver can
    // retain x==3 and falsely delete the exit path from its proof search.
    p.functions[0].ensures = mir("fn main()->i64 ensures{result==3}{return 3;}").functions[0]
        .ensures
        .clone();
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
}

#[test]
fn graph_checks_mutual_cycle_in_wholly_total_mir() {
    use rable_mir::{Expr, ExprKind, Local, Statement, Ty};
    let mut p = mir("#[total] fn a(x:i64)->i64 {return x;} #[total] fn b(x:i64)->i64{return x;}");
    for (f, target) in p.functions.iter_mut().zip(["b", "a"]) {
        let dest = f.locals.len();
        f.locals.push(Local {
            name: "temp".into(),
            ty: Ty::I64,
            mutable: true,
        });
        f.blocks[0].statements.push(Statement::Call {
            dest,
            function: target.into(),
            args: vec![Expr {
                ty: Ty::I64,
                kind: ExprKind::Local(f.params[0]),
            }],
        });
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings[0].obligation.contains("recursive call graph"),
        "{:?}",
        r.findings
    );
}
#[test]
fn graph_checks_parameter_write_and_nontotal_helper_in_malformed_mir() {
    use rable_mir::{Expr, ExprKind, Place, Statement, Ty};
    let mut p = mir(
        "fn caller()->i64 {return one(1);} #[total] fn one(x:i64)->i64 ensures{result==1} {return 1;}",
    );
    let f = p.functions[1].clone();
    let h = &mut p.functions[1];
    let param = h.params[0];
    h.blocks[0].statements.push(Statement::Assign {
        place: Place::Local(param),
        value: Expr {
            ty: Ty::I64,
            kind: ExprKind::Int(3),
        },
    });
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("writes its parameter"));
    p.functions[1] = f;
    p.functions[1].total = false;
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("explicitly total"));
}

#[test]
fn total_helper_requires_actual_termination_proof() {
    let r = check(
        "fn main()->i64 {return h(1);} #[total] fn h(x:i64)->i64 requires{x>0} {let mut n:i64=x;while n>0 invariant{n>=0} decreases{n} {n=n;} return 1;}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "h" && f.obligation.contains("decreases"))
    );
}

#[test]
fn post_call_concrete_refutation_requires_real_program_replay() {
    let r = fails(
        "fn main()->i64 ensures{result==99} {return ident(7);} #[total] fn ident(x:i64)->i64 {return x;}",
        Verdict::Refuted,
    );
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "main" && f.verdict == Verdict::Refuted)
    );
}

#[test]
fn nested_call_site_precondition_refutation_is_reproduced() {
    let r = fails(
        "fn main()->i64 {return only_positive(identity(0));} #[total] fn identity(x:i64)->i64 ensures{result==x} {return x;} #[total] fn only_positive(x:i64)->i64 requires{x>0} {return x;}",
        Verdict::Refuted,
    );
    assert!(r.findings.iter().any(|f| f.function == "main"
        && f.verdict == Verdict::Refuted
        && f.obligation.contains("call only_positive requires")));
}

#[test]
fn call_sites_follow_short_circuit_control_flow() {
    good(
        "fn main()->bool ensures{result} {return true || guarded(0);} #[total] fn guarded(x:i64)->bool requires{x!=0} {return false;}",
    );
    good(
        "fn main()->bool ensures{!result} {return false && guarded(0);} #[total] fn guarded(x:i64)->bool requires{x!=0} {return true;}",
    );
}

#[test]
fn function_contract_requires_an_explicit_result_property() {
    let r = check(
        "fn main()->i64 ensures{result==0} {return h(0);} #[total] fn h(x:i64)->i64 ensures{true} {return 1;}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "main" && f.verdict == Verdict::Refuted)
    );
}

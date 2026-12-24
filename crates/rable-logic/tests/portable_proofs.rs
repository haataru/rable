use rable_logic::linear::LinearError;
use rable_logic::portable::{MAX_PORTABLE_QUERIES, PortableProof, PortableQuery, QueryEvidence};
use rable_logic::{QueryOutcome, check_portable, generate_portable, verify, verify_with_trace};
use rable_mir::{Program, Statement, encode_program, lower};

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
const SRC: &str = "#[total] fn h(x:u8)->u8 requires{x<10} ensures{result==x+1}{return x+1;} fn f(x:u8)->u8 requires{x<10} ensures{result==x+1}{let y:u8=h(x);if y>0{return y;}else{return 0;}}";
fn prepared() -> (Program, PortableProof) {
    let p = mir(SRC);
    let proof = generate_portable(&p).expect("generate portable");
    (p, proof)
}

#[test]
fn actual_queries_complete_sat_and_unsat_and_exact_program_identity() {
    let (p, b) = prepared();
    assert_eq!(b.program, encode_program(&p).unwrap());
    assert!(
        b.queries
            .iter()
            .any(|q| matches!(q.evidence, QueryEvidence::Unsat(_)))
    );
    assert!(
        b.queries
            .iter()
            .any(|q| matches!(q.evidence, QueryEvidence::Sat(_)))
    );
    // Modular result symbols are included too; the SAT witness is not
    // restricted to initial source parameters.
    assert!(
        b.queries
            .iter()
            .any(|q| matches!(&q.evidence,QueryEvidence::Sat(v) if v.len()>1 && q.function=="f"))
    );
    for (i, q) in b.queries.iter().enumerate() {
        assert_eq!(q.id, i);
        assert!(!q.query.contains("(get-value"));
    }
    let v = check_portable(&p, &b).expect("independent admission");
    assert_eq!(v.program(), &p);
    let baseline = verify(&p).verified.unwrap();
    for f in &p.functions {
        for s in f.blocks.iter().flat_map(|b| &b.statements) {
            if let Statement::Check { id, .. } = s {
                assert_eq!(
                    baseline.check_proved(&f.name, *id),
                    v.check_proved(&f.name, *id)
                );
            }
        }
    }
}
#[test]
fn missing_extra_reordered_or_malformed_query_identity_rejects() {
    let (p, b) = prepared();
    let mut bad = b.clone();
    bad.queries.pop();
    assert!(check_portable(&p, &bad).is_err());
    let mut bad = b.clone();
    bad.queries.push(b.queries[0].clone());
    assert!(check_portable(&p, &bad).is_err());
    let mut bad = b.clone();
    bad.queries.swap(0, 1);
    assert!(check_portable(&p, &bad).is_err());
    for mutate in [
        |q: &mut PortableQuery| q.id += 1,
        |q: &mut PortableQuery| q.function.push('_'),
        |q: &mut PortableQuery| q.obligation.push('_'),
        |q: &mut PortableQuery| q.query.push(' '),
    ] {
        let mut bad = b.clone();
        mutate(&mut bad.queries[0]);
        assert!(matches!(
            check_portable(&p, &bad),
            Err(LinearError::InvalidCertificate(_))
        ));
    }
}
#[test]
fn sat_evidence_missing_extra_unsorted_wrong_type_or_false_rejects() {
    let (p, b) = prepared();
    let index = b
        .queries
        .iter()
        .position(|q| matches!(&q.evidence,QueryEvidence::Sat(v) if v.len()>1))
        .unwrap_or_else(|| {
            b.queries
                .iter()
                .position(|q| matches!(&q.evidence,QueryEvidence::Sat(v) if !v.is_empty()))
                .unwrap()
        });
    for mutate in [
        |v: &mut Vec<(String, String)>| {
            v.pop();
        },
        |v: &mut Vec<(String, String)>| v.push(("zzz".into(), "0".into())),
        |v: &mut Vec<(String, String)>| v.insert(0, v[0].clone()),
        |v: &mut Vec<(String, String)>| v[0].1 = "false".into(),
        |v: &mut Vec<(String, String)>| v[0].1 = "0001".into(),
        |v: &mut Vec<(String, String)>| v[0].1 = "340282366920938463463374607431768211456".into(),
        |v: &mut Vec<(String, String)>| v[0].1 = "255".into(),
    ] {
        let mut bad = b.clone();
        let QueryEvidence::Sat(v) = &mut bad.queries[index].evidence else {
            unreachable!()
        };
        mutate(v);
        assert!(
            check_portable(&p, &bad).is_err(),
            "{:?}",
            bad.queries[index].evidence
        );
    }
}
#[test]
fn unsat_certificate_and_evidence_kind_cannot_be_substituted() {
    let (p, b) = prepared();
    let ui=b.queries.iter().position(|q|matches!(&q.evidence,QueryEvidence::Unsat(c) if c.branches.iter().any(|branch|!branch.multipliers.is_empty()))).unwrap();
    let si = b
        .queries
        .iter()
        .position(|q| matches!(&q.evidence, QueryEvidence::Sat(_)))
        .unwrap();
    let mut bad = b.clone();
    let QueryEvidence::Unsat(c) = &mut bad.queries[ui].evidence else {
        unreachable!()
    };
    let row = &mut c
        .branches
        .iter_mut()
        .find(|branch| !branch.multipliers.is_empty())
        .unwrap()
        .multipliers[0];
    row.1 = 0;
    assert!(check_portable(&p, &bad).is_err());
    let mut bad = b.clone();
    bad.queries[ui].evidence = b.queries[si].evidence.clone();
    assert!(check_portable(&p, &bad).is_err());
    let mut bad = b.clone();
    bad.queries[si].evidence = b.queries[ui].evidence.clone();
    assert!(check_portable(&p, &bad).is_err());
}
#[test]
fn stale_source_and_changed_guard_identity_rejected() {
    let (p, b) = prepared();
    let stale = mir(&SRC.replace("result==x+1", "result==x+2"));
    assert!(check_portable(&stale, &b).is_err());
    // Same proof behavior, different typed source/check spans.
    let shifted = mir(&format!("\n{SRC}"));
    assert_ne!(
        encode_program(&p).unwrap(),
        encode_program(&shifted).unwrap()
    );
    assert!(check_portable(&shifted, &b).is_err());
    let mut bad = b;
    bad.program[0] ^= 1;
    assert!(check_portable(&p, &bad).is_err());
}
#[test]
fn contradictory_entry_precondition_cannot_be_certified_or_falsely_claimed_sat() {
    let p = mir("fn f(x:i64)->i64 requires{x<0 && x>=0}{return x;}");
    assert!(generate_portable(&p).is_err());
    let (_, trace) = verify_with_trace(&p);
    // The actual entry feasibility query is contradictory. Fabricating a
    // SAT response cannot allow the traversal to skip nonvacuity checking.
    let q = trace
        .iter()
        .find(|q| q.outcome == QueryOutcome::Unsat && q.obligation.contains("entry preconditions"))
        .expect("contradictory entry query");
    let forged = PortableProof {
        program: encode_program(&p).unwrap(),
        queries: vec![PortableQuery {
            id: q.id,
            function: q.function.clone(),
            obligation: q.obligation.clone(),
            query: q.smtlib.clone(),
            evidence: QueryEvidence::Sat(vec![("v0".into(), "0".into())]),
        }],
    };
    assert!(check_portable(&p, &forged).is_err());
}
#[test]
fn unsupported_profiles_fail_closed_and_query_count_is_bounded() {
    for src in [
        "fn f()->u8{return 1|2;}",
        "fn f(x:i64)->i64 requires{x==2} ensures{result==4}{return x*x;}",
        "fn f(x:i64)->i64 ensures{forall k:i64 in 0..x{k>=0}}{return x;}",
    ] {
        let p = mir(src);
        assert!(generate_portable(&p).is_err(), "{src}");
    }
    let (p, b) = prepared();
    let mut bad = b.clone();
    bad.queries = vec![b.queries[0].clone(); MAX_PORTABLE_QUERIES + 1];
    assert!(matches!(
        check_portable(&p, &bad),
        Err(LinearError::ResourceLimit(_))
    ));
}

#[test]
fn signed_and_boolean_sat_witness_values_are_canonical_and_complete() {
    let p = mir("fn f(b:bool,x:i8)->i8 requires{b && x==(-7)} ensures{result==x}{return x;}");
    let proof = generate_portable(&p).expect("typed complete SAT model");
    assert!(proof.queries.iter().any(|q|matches!(&q.evidence,QueryEvidence::Sat(values) if values==&[("v0".to_string(),"true".to_string()),("v1".to_string(),"-7".to_string())])));
    assert!(check_portable(&p, &proof).is_ok());
}

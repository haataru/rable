//! Public API adversarial-shape and arithmetic cross-checks, independent of
//! normalizer/search implementation details.
use rable_logic::linear::{
    BranchCertificate, Certificate, LinearError, certify_query, check_query_certificate,
};

const WEIGHTED: &str = "
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ (* 2 x) (* 3 y)) 1))
(assert (>= x 1))
(assert (>= y 1))
(check-sat)
";
const DNF: &str = "
(declare-const x Int)
(declare-const y Int)
(assert (or (and (<= x 0) (>= x 1)) (and (< y 0) (>= y 0))))
(check-sat)
";
fn branch(multipliers: &[(usize, i128)]) -> BranchCertificate {
    BranchCertificate {
        multipliers: multipliers.to_vec(),
    }
}

#[test]
fn independent_weighted_witness_and_generated_one_agree() {
    // Rows: 2*x+3*y <= 1, -x <= -1, -y <= -1.
    // 1*row0 + 2*row1 + 3*row2 gives 0 <= -4.
    let manual = Certificate {
        branches: vec![branch(&[(0, 1), (1, 2), (2, 3)])],
    };
    check_query_certificate(WEIGHTED, &manual).unwrap();
    let generated = certify_query(WEIGHTED).unwrap();
    check_query_certificate(WEIGHTED, &generated).unwrap();
    assert_eq!(generated, certify_query(WEIGHTED).unwrap());
    // Changing the right side to 5 makes x=1,y=1 an actual satisfying model.
    let sat = WEIGHTED.replace("(* 3 y)) 1", "(* 3 y)) 5");
    assert!(matches!(
        certify_query(&sat),
        Err(LinearError::NotCertified(_))
    ));
    assert!(check_query_certificate(&sat, &manual).is_err());
    assert!(check_query_certificate(&sat, &generated).is_err());
}
#[test]
fn tampering_cannot_turn_a_non_witness_into_admission() {
    for multipliers in [
        vec![],
        vec![(0, 0), (1, 2), (2, 3)],
        vec![(0, 1), (1, -2), (2, 3)],
        vec![(0, 1), (0, 1), (1, 4), (2, 6)], // duplicated row, even if sum cancels
        vec![(1, 2), (0, 1), (2, 3)],         // unsorted
        vec![(0, 1), (1, 2), (3, 3)],
        vec![(0, 1), (1, 2), (2, 2)],
        vec![(0, i128::MAX), (1, 2), (2, 3)], // overflow in weighted coefficient
    ] {
        assert!(
            check_query_certificate(
                WEIGHTED,
                &Certificate {
                    branches: vec![BranchCertificate { multipliers }]
                }
            )
            .is_err()
        );
    }
    assert!(check_query_certificate(WEIGHTED, &Certificate { branches: vec![] }).is_err());
    let twice = Certificate {
        branches: vec![
            branch(&[(0, 1), (1, 2), (2, 3)]),
            branch(&[(0, 1), (1, 2), (2, 3)]),
        ],
    };
    assert!(check_query_certificate(WEIGHTED, &twice).is_err());
}

#[test]
fn dnf_requires_each_branch_and_preserves_strict_bound() {
    let manual = Certificate {
        branches: vec![branch(&[(0, 1), (1, 1)]), branch(&[(0, 1), (1, 1)])],
    };
    check_query_certificate(DNF, &manual).unwrap();
    let generated = certify_query(DNF).unwrap();
    assert_eq!(generated.branches.len(), 2);
    check_query_certificate(DNF, &generated).unwrap();
    let mut missing = generated.clone();
    missing.branches.pop();
    assert!(check_query_certificate(DNF, &missing).is_err());
    let mut extra = generated.clone();
    extra.branches.push(extra.branches[0].clone());
    assert!(check_query_certificate(DNF, &extra).is_err());
    let sat = DNF.replace("(< y 0)", "(<= y 0)"); // Second branch now satisfiable at y=0.
    assert!(matches!(
        certify_query(&sat),
        Err(LinearError::NotCertified(_))
    ));
    assert!(check_query_certificate(&sat, &manual).is_err());
}
#[test]
fn exact_complements_equality_and_boolean_atoms() {
    let scripts = [
        "(declare-const x Int)(assert (not (<= x 2)))(assert (<= x 2))(check-sat)",
        "(declare-const x Int)(assert (not (< x 2)))(assert (< x 2))(check-sat)",
        "(declare-const x Int)(assert (= x 2))(assert (distinct x 2))(check-sat)",
        "(declare-const x Int)(assert (not (distinct x 2)))(assert (not (= x 2)))(check-sat)",
        "(declare-const b Bool)(assert b)(assert (not b))(check-sat)",
        "(declare-const b Bool)(declare-const x Int)(assert (not (or b (< x 0))))(assert (or b (< x 0)))(check-sat)",
    ];
    for q in scripts {
        let proof = certify_query(q).unwrap_or_else(|e| panic!("{q}: {e}"));
        check_query_certificate(q, &proof).unwrap();
    }
}
#[test]
fn false_empty_dnf_and_true_branch_are_not_confused() {
    let empty = Certificate { branches: vec![] };
    let false_query = "(assert false)(check-sat)";
    check_query_certificate(false_query, &empty).unwrap();
    assert_eq!(certify_query(false_query).unwrap(), empty);
    for true_query in [
        "(assert true)(check-sat)",
        "(check-sat)",
        "(assert (or true false))(check-sat)",
    ] {
        assert!(certify_query(true_query).is_err());
        assert!(check_query_certificate(true_query, &empty).is_err());
        assert!(
            check_query_certificate(
                true_query,
                &Certificate {
                    branches: vec![branch(&[])]
                }
            )
            .is_err()
        );
    }
}
#[test]
fn unsupported_dead_terms_and_arithmetic_overflow_fail_closed() {
    let bad = [
        "(declare-const x Int)(assert (and false (= (* x x) 2)))(check-sat)",
        "(declare-const x Int)(assert (or true (= (div x 2) 3)))(check-sat)",
        "(assert (<= (+ 170141183460469231731687303715884105727 1) 0))(check-sat)",
        "(assert false)(assert (= undeclared 2))(check-sat)",
        "(assert false)(check-sat)(assert true)",
        "(declare-const x Int)(declare-const x Int)(assert false)(check-sat)",
        "(declare-const b Bool)(assert (<= b 0))(check-sat)",
    ];
    for q in bad {
        assert!(certify_query(q).is_err(), "{q}");
        assert!(
            check_query_certificate(q, &Certificate { branches: vec![] }).is_err(),
            "{q}"
        );
    }
}

#[test]
fn bounded_truth_table_crosscheck_cannot_admit_satisfiable_query() {
    // All values of x are covered by the fixed domain [-2,2]. Check query
    // semantics without the normalizer or the SMT solver.
    let mut unsat = 0;
    let mut sat = 0;
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                // Bounds + ((x<a || x>=b) && !(x<=c)).
                let q = format!(
                    "(declare-const x Int)(assert (>= x (- 2))) (assert (<= x 2)) (assert (and (or (< x {}) (>= x {})) (not (<= x {}))))(check-sat)",
                    numeral(a),
                    numeral(b),
                    numeral(c)
                );
                let exists = (-2..=2).any(|x| (x < a || x >= b) && x > c);
                if exists {
                    sat += 1;
                    assert!(
                        matches!(certify_query(&q), Err(LinearError::NotCertified(_))),
                        "{q}"
                    );
                } else {
                    unsat += 1;
                    let cert =
                        certify_query(&q).expect("one-variable contradiction should be found");
                    check_query_certificate(&q, &cert).unwrap();
                }
            }
        }
    }
    assert!(sat > 0 && unsat > 0);
}

fn numeral(n: i32) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

#[test]
fn rational_elimination_is_not_an_integer_complete_solver() {
    // 2*x=1 has no integer solution, but x=1/2 satisfies its rational
    // relaxation, so positive weighted linear contradictions cannot prove it.
    // Incompleteness is safe: never invent a multiplier witness.
    let q = "(declare-const x Int)(assert (= (* 2 x) 1))(check-sat)";
    assert!(matches!(
        certify_query(q),
        Err(LinearError::NotCertified(_))
    ));
}

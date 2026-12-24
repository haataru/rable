//! Symbolic numeric side conditions for the owned-buffer shape contract.
//! No custom SMT fragments, inferred heap facts, or code-admission capability.
use super::Element;
use crate::{Verdict, linear};
use std::fmt::Write;

/// Rigid symbolic coordinate, or an exact nonnegative number of elements.
#[derive(Clone, Copy, Debug)]
pub enum Bound {
    Const(u64),
    Input(u8),
}

impl Bound {
    fn render(self, arity: usize) -> Option<String> {
        match self {
            Self::Const(n) => Some(n.to_string()),
            Self::Input(i) if usize::from(i) < arity => Some(format!("b{i}")),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Fact {
    Le(Bound, Bound),
    Lt(Bound, Bound),
}

/// A goal concerns numeric shape only. It never authenticates the place,
/// element type, identity, live loan, or source that supplied the assumptions.
#[derive(Clone, Copy, Debug)]
pub enum Goal {
    Read {
        index: Bound,
        initialized: Bound,
        capacity: Bound,
    },
    Append {
        initialized: Bound,
        capacity: Bound,
    },
    View {
        lo: Bound,
        hi: Bound,
        initialized: Bound,
    },
    /// Disjoint valid half-open ranges, including empty interior ranges.
    Separate {
        lo: Bound,
        hi: Bound,
        other_lo: Bound,
        other_hi: Bound,
    },
    Layout {
        capacity: Bound,
        element: Element,
    },
}

impl Goal {
    fn predicate(self, arity: usize) -> Option<String> {
        let v = |b: Bound| b.render(arity);
        Some(match self {
            Self::Read {
                index,
                initialized,
                capacity,
            } => {
                let (i, n, c) = (v(index)?, v(initialized)?, v(capacity)?);
                format!("(and (< {i} {n}) (<= {n} {c}))")
            }
            Self::Append {
                initialized,
                capacity,
            } => format!("(< {} {})", v(initialized)?, v(capacity)?),
            Self::View {
                lo,
                hi,
                initialized,
            } => {
                let (l, h) = (v(lo)?, v(hi)?);
                format!("(and (<= {l} {h}) (<= {h} {}))", v(initialized)?)
            }
            Self::Separate {
                lo,
                hi,
                other_lo,
                other_hi,
            } => {
                let (a, b, c, d) = (v(lo)?, v(hi)?, v(other_lo)?, v(other_hi)?);
                format!(
                    "(and (<= {a} {b}) (<= {c} {d}) (or (= {a} {b}) (= {c} {d}) (<= {b} {c}) (<= {d} {a})))"
                )
            }
            Self::Layout { capacity, element } => {
                format!("(<= (* {} {}) {})", element.width(), v(capacity)?, i64::MAX)
            }
        })
    }
}

/// Prove premises => goal over arbitrary u64 coordinates using the existing
/// independently checked linear certificates. The caller must supply one
/// feasible valuation: unsatisfiable premises cannot give a vacuous success.
/// A falsifying valuation proves refutation; incomplete search, invalid slot,
/// budget exhaustion, or lack of a witness returns Unknown, never Proved.
/// The returned verdict is about that implication alone, not an actual MIR.
pub fn check(facts: &[Fact], goal: Goal, example: &[u64]) -> Verdict {
    // Additional local construction caps; do not extend any solver/replay budget.
    if example.len() > 16 || facts.len() > 64 {
        return Verdict::Unknown;
    }
    let arity = example.len();
    let mut assumptions = String::new();
    for i in 0..arity {
        writeln!(assumptions, "(declare-const b{i} Int)").unwrap();
    }
    let mut witness = Vec::new();
    for (i, n) in example.iter().enumerate() {
        let name = format!("b{i}");

        writeln!(assumptions, "(assert (<= 0 {name}))").unwrap();
        writeln!(assumptions, "(assert (<= {name} {}))", u64::MAX).unwrap();
        witness.push((name, n.to_string()));
    }
    for fact in facts {
        let (op, x, y) = match *fact {
            Fact::Le(x, y) => ("<=", x, y),
            Fact::Lt(x, y) => ("<", x, y),
        };
        let (Some(x), Some(y)) = (x.render(arity), y.render(arity)) else {
            return Verdict::Unknown;
        };
        writeln!(assumptions, "(assert ({op} {x} {y}))").unwrap();
    }
    let Some(pred) = goal.predicate(arity) else {
        return Verdict::Unknown;
    };
    if linear::check_query_model(&format!("{assumptions}(check-sat)"), &witness).is_err() {
        return Verdict::Unknown;
    }
    let query = format!("{assumptions}(assert (not {pred}))\n(check-sat)");
    if linear::check_query_model(&query, &witness).is_ok() {
        return Verdict::Refuted;
    }
    match linear::certify_query(&query) {
        Ok(_) => Verdict::Proved,
        Err(_) => Verdict::Unknown,
    }
}

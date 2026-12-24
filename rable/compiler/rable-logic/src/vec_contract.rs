//! Symbolic edge contracts for the first single-owner byte-buffer profile.
//! This is an IR-neutral specification, not native admission. All normal
//! edges must be explored by a future CFG verifier; status is never assumed.
use crate::{Verdict, linear, owned::Place};
use std::fmt::Write;

/// This is a profile limit matching the experimental Linux buffer ABI.
pub const MAX_CAPACITY: u64 = 1024 * 1024;

/// Nonnegative mathematical expression (constant or input + offset).
/// Inputs range over u64; the sum does not wrap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Number {
    Constant(u64),
    Input { slot: u8, offset: u64 },
}

impl Number {
    fn render(self, arity: usize) -> Option<String> {
        match self {
            Self::Constant(n) => Some(n.to_string()),
            Self::Input { slot, offset } if usize::from(slot) < arity => {
                Some(format!("(+ n{slot} {offset})"))
            }
            _ => None,
        }
    }

    fn next(self) -> Option<Self> {
        Some(match self {
            Self::Constant(n) => Self::Constant(n.checked_add(1)?),
            Self::Input { slot, offset } => Self::Input {
                slot,
                offset: offset.checked_add(1)?,
            },
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fact {
    Le(Number, Number),
    Lt(Number, Number),
}

impl Fact {
    fn render(self, arity: usize) -> Option<String> {
        let (op, a, b) = match self {
            Self::Le(a, b) => ("<=", a, b),
            Self::Lt(a, b) => ("<", a, b),
        };
        Some(format!("({op} {} {})", a.render(arity)?, b.render(arity)?))
    }
}

/// Logical state of this one local buffer. Owner liveness and lack of
/// escaping/active loans must be established by the MIR ownership pass.
/// Integration must bind the sequence of initialized bytes to the exact
/// logical allocation and MIR state, not just to this numerical projection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Vacant,
    Live {
        owner: Place,
        len: Number,
        cap: Number,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// An infallible empty sentinel; no native token exists until positive reserve.
    Empty {
        owner: Place,
    },
    /// Absolute target capacity, a lower target is a successful no-op.
    ReserveTo {
        owner: Place,
        target: Number,
    },
    /// Does not implicitly grow in this profile.
    Push {
        owner: Place,
        byte: Number,
    },
    Len {
        owner: Place,
    },
    At {
        owner: Place,
        index: Number,
    },
    Drop {
        owner: Place,
    },
}

impl Operation {
    fn owner(self) -> Place {
        match self {
            Self::Empty { owner }
            | Self::ReserveTo { owner, .. }
            | Self::Push { owner, .. }
            | Self::Len { owner }
            | Self::At { owner, .. }
            | Self::Drop { owner } => owner,
        }
    }
}

/// Relation of the entire initialized byte sequence in the post-state to
/// the pre-state. Reserve success and failure preserve bytes *exactly*.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bytes {
    Frame,
    FreshEmpty,
    Appended(Number),
    Consumed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Unit,
    Status(bool),
    Length(Number),
    /// Value is the selected byte of the pre-state initialized sequence,
    /// not an unconstrained new variable in 0..255.
    ByteAt(Number),
    /// Abnormal exit (no normal CFG successor).
    Abort,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    /// Conjunction of conditions on the input state. Empty means true.
    /// A successful checked precondition is not required separately on a
    /// status-dependent edge, but all edge conditions must be explored.
    pub when: Vec<Fact>,
    pub state: State,
    pub bytes: Bytes,
    pub exit: Exit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    WrongOwner,
    AlreadyLive,
    Vacant,
    /// A complete feasible numeric example violates the requirement.
    Refuted,
    /// Incomplete proof, invalid input slots, infeasible witness or budget.
    Unknown,
}

fn assumptions(facts: &[Fact], arity: usize) -> Option<String> {
    if facts.len() > 64 || arity > 16 {
        return None;
    }

    let mut script = String::new();
    for i in 0..arity {
        writeln!(script, "(declare-const n{i} Int)").unwrap();
    }
    for i in 0..arity {
        writeln!(
            script,
            "(assert (<= 0 n{i}))\n(assert (<= n{i} {}))",
            u64::MAX
        )
        .unwrap();
    }
    for fact in facts {
        let f = fact.render(arity)?;
        writeln!(script, "(assert {f})").unwrap();
    }
    Some(script)
}

/// Discard an edge only when the exact conjunction has an independently
/// replayed contradiction certificate. Lack of one is Unknown.
pub fn infeasible(facts: &[Fact], arity: usize) -> Verdict {
    let Some(script) = assumptions(facts, arity) else {
        return Verdict::Unknown;
    };
    match linear::certify_query(&format!("{script}(check-sat)")) {
        Ok(_) => Verdict::Proved,
        Err(_) => Verdict::Unknown,
    }
}

/// Check a numeric implication against the exact generated linear query.
/// Only an independently replayed contradiction certificate proves it;
/// a feasible example is required so contradictory path inputs cannot win.
pub fn check(facts: &[Fact], goals: &[Fact], witness: &[u64]) -> Verdict {
    if facts.len() > 64 || goals.len() > 16 || witness.len() > 16 {
        return Verdict::Unknown;
    }
    let arity = witness.len();
    let Some(script) = assumptions(facts, arity) else {
        return Verdict::Unknown;
    };
    let model: Vec<_> = witness
        .iter()
        .enumerate()
        .map(|(i, n)| (format!("n{i}"), n.to_string()))
        .collect();
    if linear::check_query_model(&format!("{script}(check-sat)"), &model).is_err() {
        return Verdict::Unknown;
    }
    let mut unknown = false;
    for goal in goals {
        let Some(g) = goal.render(arity) else {
            return Verdict::Unknown;
        };
        let query = format!("{script}(assert (not {g}))\n(check-sat)");
        if linear::check_query_model(&query, &model).is_ok() {
            return Verdict::Refuted;
        }
        if linear::certify_query(&query).is_err() {
            unknown = true;
        }
    }
    if unknown {
        Verdict::Unknown
    } else {
        Verdict::Proved
    }
}

/// Generate the complete set of contract edges from an established input
/// state and operation. Never trust a caller-supplied unchanged-state or
/// success claim. For an in-range grow either allocator response is possible.
/// Only a later CFG verifier can establish all real incoming assumptions and
/// check its postconditions on every feasible normal edge. There is no
/// constructor here for a verified MIR program.
pub fn transfer(
    state: State,
    op: Operation,
    facts: &[Fact],
    witness: &[u64],
) -> Result<Vec<Edge>, Reject> {
    use Fact::{Le, Lt};
    use Number::Constant as C;
    let edge = |when, state, bytes, exit| Edge {
        when,
        state,
        bytes,
        exit,
    };
    let owner = op.owner();
    let mut requirements = Vec::new();
    let (len, cap) = match state {
        State::Vacant => {
            if !matches!(op, Operation::Empty { .. }) {
                return Err(Reject::Vacant);
            }
            (C(0), C(0))
        }
        State::Live {
            owner: actual,
            len,
            cap,
        } => {
            if matches!(op, Operation::Empty { .. }) {
                return Err(Reject::AlreadyLive);
            }
            if actual != owner {
                return Err(Reject::WrongOwner);
            }
            requirements.extend([Le(len, cap), Le(cap, C(MAX_CAPACITY))]);
            (len, cap)
        }
    };
    match op {
        Operation::At { index, .. } => requirements.push(Lt(index, len)),
        Operation::Push { byte, .. } => requirements.push(Le(byte, C(255))),
        Operation::ReserveTo { target, .. } => requirements.push(Le(target, C(u64::MAX))),
        _ => {}
    }
    match check(facts, &requirements, witness) {
        Verdict::Refuted => return Err(Reject::Refuted),
        Verdict::Unknown => return Err(Reject::Unknown),
        Verdict::Proved => {}
    };
    let unchanged = |when, exit| edge(when, state, Bytes::Frame, exit);
    let live = |len, cap| State::Live { owner, len, cap };
    Ok(match op {
        Operation::Empty { .. } => vec![edge(
            vec![],
            live(C(0), C(0)),
            Bytes::FreshEmpty,
            Exit::Unit,
        )],
        Operation::ReserveTo { target, .. } => {
            let grow = vec![Lt(cap, target), Le(target, C(MAX_CAPACITY))];
            vec![
                unchanged(vec![Le(target, cap)], Exit::Status(true)),
                edge(
                    grow.clone(),
                    live(len, target),
                    Bytes::Frame,
                    Exit::Status(true),
                ),
                unchanged(grow, Exit::Status(false)),
                unchanged(vec![Lt(C(MAX_CAPACITY), target)], Exit::Status(false)),
            ]
        }
        Operation::Push { byte, .. } => vec![
            edge(
                vec![Lt(len, cap)],
                live(len.next().ok_or(Reject::Unknown)?, cap),
                Bytes::Appended(byte),
                Exit::Status(true),
            ),
            unchanged(vec![Le(cap, len)], Exit::Status(false)),
        ],
        Operation::Len { .. } => vec![unchanged(vec![], Exit::Length(len))],
        Operation::At { index, .. } => vec![unchanged(vec![], Exit::ByteAt(index))],
        Operation::Drop { .. } => vec![
            edge(vec![], State::Vacant, Bytes::Consumed, Exit::Unit),
            // Native mapping-release failure is abnormal, not successful
            // consumption. Normal totality depends on private mapping release.
            unchanged(vec![Lt(C(0), cap)], Exit::Abort),
        ],
    })
}

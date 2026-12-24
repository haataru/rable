//! An independent explicit, predicative dependent-term kernel.
//! This is an experimental fragment, not AnTT or a proof of the Rust compiler.
mod check;
mod normalize;
mod parse;
pub use check::{check_closed, infer_closed};
pub use parse::{Theorem, parse_theorem};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(u32),
    Sort(u32),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Term>, Box<Term>),
    App(Box<Term>, Box<Term>),
    Sigma(Box<Term>, Box<Term>),
    Pair {
        sigma: Box<Term>,
        first: Box<Term>,
        second: Box<Term>,
    },
    Fst(Box<Term>),
    Snd(Box<Term>),
    Nat,
    Zero,
    Succ(Box<Term>),
    NatElim {
        motive: Box<Term>,
        base: Box<Term>,
        step: Box<Term>,
        scrutinee: Box<Term>,
    },
    Bool,
    False,
    True,
    BoolElim {
        motive: Box<Term>,
        false_case: Box<Term>,
        true_case: Box<Term>,
        scrutinee: Box<Term>,
    },
    Unit,
    Star,
    UnitElim {
        motive: Box<Term>,
        star_case: Box<Term>,
        scrutinee: Box<Term>,
    },
    Empty,
    EmptyElim {
        motive: Box<Term>,
        scrutinee: Box<Term>,
    },
    Eq {
        ty: Box<Term>,
        lhs: Box<Term>,
        rhs: Box<Term>,
    },
    Refl {
        ty: Box<Term>,
        value: Box<Term>,
    },
    Transport {
        ty: Box<Term>,
        from: Box<Term>,
        to: Box<Term>,
        motive: Box<Term>,
        proof: Box<Term>,
        value: Box<Term>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
    Invalid(String),
    ResourceLimit(String),
}
impl core::fmt::Display for KernelError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Invalid(s) => write!(f, "invalid proof term: {s}"),
            Self::ResourceLimit(s) => write!(f, "proof checking inconclusive: {s}"),
        }
    }
}
impl std::error::Error for KernelError {}
pub type KResult<T> = Result<T, KernelError>;
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub steps: usize,
    pub max_depth: usize,
    pub max_nodes: usize,
    pub max_universe: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            steps: 200_000,
            max_depth: 128,
            max_nodes: 100_000,
            max_universe: 16,
        }
    }
}
pub(crate) struct Budget {
    pub(crate) remaining: usize,
    pub(crate) limits: Limits,
}
impl Budget {
    pub(crate) fn new(limits: Limits) -> KResult<Self> {
        if limits.max_depth > 256
            || limits.max_nodes > 1_000_000
            || limits.steps > 10_000_000
            || limits.max_universe > 64
        {
            return Err(KernelError::ResourceLimit(
                "requested resource bound exceeds prototype limit".into(),
            ));
        }
        Ok(Self {
            remaining: limits.steps,
            limits,
        })
    }
    pub(crate) fn tick(&mut self, depth: usize) -> KResult<()> {
        if depth > self.limits.max_depth {
            return Err(KernelError::ResourceLimit("term depth".into()));
        }
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| KernelError::ResourceLimit("normalization/checking fuel".into()))?;
        Ok(())
    }
}

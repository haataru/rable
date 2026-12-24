//! Independently replayable rule for the first counted, pre-reserved byte
//! input loop. It is not a general effect CFG verifier or an admission API.
//! The caller of a future integration must bind these symbolic expressions
//! to the exact MIR body, prove entry prerequisites and check cleanup.
use crate::{
    Verdict,
    vec_contract::{self, Fact, MAX_CAPACITY, Number},
};

pub const LOOP_LIMIT: u64 = 64;
const LEN: Number = Number::Input { slot: 0, offset: 0 };
const ATTEMPTS: Number = Number::Input { slot: 1, offset: 0 };
const CAPACITY: Number = Number::Input { slot: 2, offset: 0 };
const LIMIT: Number = Number::Input { slot: 3, offset: 0 };
const READ_BYTE: Number = Number::Input { slot: 4, offset: 0 };
const NEXT_LEN: Number = Number::Input { slot: 0, offset: 1 };
const NEXT_ATTEMPT: Number = Number::Input { slot: 1, offset: 1 };
const C0: Number = Number::Constant(0);

/// Exact symbolic byte origin. ReadByte denotes a *fresh* universally
/// quantified byte of this operation, never a remembered prior sample.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteExpr {
    ReadByte,
    Literal(u8),
}

/// Symbolic sequence over an arbitrary shared prior initialized prefix P.
/// Prior is the *same* P for the buffer and the successful-read projection.
/// Structural equality here is sufficient for these fixed constructors;
/// arbitrary sequence equations are not part of this rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefixExpr {
    Empty,
    Prior,
    Snoc(ByteExpr),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnerFrame {
    Preserved,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub len: Number,
    pub attempts: Number,
    pub cap: Number,
    pub limit: Number,
    pub initialized: PrefixExpr,
    pub successful_reads: PrefixExpr,
    pub owner_frame: OwnerFrame,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Response {
    Data,
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    Header,
    StopEof,
    StopError,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadEdge {
    pub response: Response,
    pub next: Next,
    pub destination_byte: ByteExpr,
    pub after: State,
}

/// Restricted proof-rule description. There is one read on each guarded
/// iteration, exactly one append on Data, no append on EOF/error, and no
/// other operation. Enter is the success-side empty pre-reservation shape;
/// exhausting the read limit is a zero-effect normal exit.
#[derive(Clone, Debug)]
pub struct ReadLoopRule {
    pub enter: State,
    pub guard: Fact,
    pub reads: Vec<ReadEdge>,
    pub exhausted: State,
}

fn state(len: Number, attempts: Number, prefix: PrefixExpr) -> State {
    State {
        len,
        attempts,
        cap: CAPACITY,
        limit: LIMIT,
        initialized: prefix,
        successful_reads: prefix,
        owner_frame: OwnerFrame::Preserved,
    }
}
fn read_edge(response: Response) -> ReadEdge {
    match response {
        Response::Data => ReadEdge {
            response,
            next: Next::Header,
            destination_byte: ByteExpr::ReadByte,
            after: state(NEXT_LEN, NEXT_ATTEMPT, PrefixExpr::Snoc(ByteExpr::ReadByte)),
        },
        Response::Eof => ReadEdge {
            response,
            next: Next::StopEof,
            destination_byte: ByteExpr::Literal(0),
            after: state(LEN, NEXT_ATTEMPT, PrefixExpr::Prior),
        },
        Response::Error => ReadEdge {
            response,
            next: Next::StopError,
            destination_byte: ByteExpr::Literal(0),
            after: state(LEN, NEXT_ATTEMPT, PrefixExpr::Prior),
        },
    }
}

/// Candidate canonical rule, not evidence of its validity. check_rule
/// independently checks all its numerical and primitive sequence conditions.
pub fn counted_read() -> ReadLoopRule {
    ReadLoopRule {
        enter: state(C0, C0, PrefixExpr::Empty),
        guard: Fact::Lt(LEN, LIMIT),
        reads: [Response::Data, Response::Eof, Response::Error]
            .into_iter()
            .map(read_edge)
            .collect(),
        exhausted: state(LEN, ATTEMPTS, PrefixExpr::Prior),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Entry,
    Guard,
    Data,
    Eof,
    Error,
    Exhausted,
    Responses,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleFailure {
    /// A concrete feasible numeric witness violates a required proposition.
    Refuted(Stage),
    /// A primitive sequence/effect or response classification differs from
    /// the specified rule. No claim about a different loop's correctness.
    WrongRelation(Stage),
    /// Unsupported expression, inconclusive certificate, or local limit.
    Unknown(Stage),
}

fn same(a: Number, b: Number) -> [Fact; 2] {
    [Fact::Le(a, b), Fact::Le(b, a)]
}
fn complement(f: Fact) -> Fact {
    match f {
        Fact::Lt(a, b) => Fact::Le(b, a),
        Fact::Le(a, b) => Fact::Lt(b, a),
    }
}
fn prior_slot(n: Number) -> bool {
    !matches!(n,Number::Input{slot,..} if slot>=4)
}
fn prior_guard(f: Fact) -> bool {
    match f {
        Fact::Lt(a, b) | Fact::Le(a, b) => prior_slot(a) && prior_slot(b),
    }
}
fn header() -> Vec<Fact> {
    let mut facts = Vec::from(same(LEN, ATTEMPTS));
    facts.extend([
        Fact::Le(LEN, LIMIT),
        Fact::Le(LIMIT, Number::Constant(LOOP_LIMIT)),
        Fact::Le(LIMIT, CAPACITY),
        Fact::Le(CAPACITY, LIMIT),
        Fact::Le(CAPACITY, Number::Constant(MAX_CAPACITY)),
    ]);
    facts
}

// Witnesses demonstrate a nonempty domain and can refute boundary errors.
// They do NOT establish any universal goal. Every successful numerical
// implication must go through the existing independent linear certificate
// replay. Coordinates: len, attempts, capacity, limit, fresh read byte.
// A proof for one representative valuation never counts as success.
const WITNESSES: &[[u64; 5]] = &[
    [0, 0, 0, 0, 0],
    [0, 0, 1, 1, 0],
    [0, 0, 2, 1, 255],
    [1, 1, 1, 1, 0],
    [1, 1, 64, 64, 37],
    [63, 63, 64, 64, 255],
    [64, 64, 64, 64, 0],
    [2, 2, MAX_CAPACITY, 3, 1],
];

fn prove(stage: Stage, facts: &[Fact], goals: &[Fact]) -> Result<(), RuleFailure> {
    for witness in WITNESSES {
        match vec_contract::check(facts, goals, witness) {
            Verdict::Proved => return Ok(()),
            Verdict::Refuted => return Err(RuleFailure::Refuted(stage)),
            Verdict::Unknown => {}
        }
    }
    Err(RuleFailure::Unknown(stage))
}

/// Check both the numeric frame and the primitive exact sequence frame.
/// No user-supplied solver facts about sequences or unconstrained IDs.
fn compare(
    stage: Stage,
    facts: &[Fact],
    actual: State,
    expected: State,
) -> Result<(), RuleFailure> {
    if actual.initialized != expected.initialized
        || actual.successful_reads != expected.successful_reads
        || actual.owner_frame != expected.owner_frame
    {
        return Err(RuleFailure::WrongRelation(stage));
    }
    let goals: Vec<_> = [
        same(actual.len, expected.len),
        same(actual.attempts, expected.attempts),
        same(actual.cap, expected.cap),
        same(actual.limit, expected.limit),
    ]
    .into_iter()
    .flatten()
    .collect();
    prove(stage, facts, &goals)
}

fn check_entry(rule: &ReadLoopRule) -> Result<(), RuleFailure> {
    // All coordinates are nonnegative by the typed numeric profile. Entry
    // length and attempts are not assumptions about a caller's state:
    // the rule's entry action explicitly supplies zero to both.
    let premises = [
        Fact::Le(LIMIT, Number::Constant(LOOP_LIMIT)),
        Fact::Le(LIMIT, CAPACITY),
        Fact::Le(CAPACITY, LIMIT),
        Fact::Le(CAPACITY, Number::Constant(MAX_CAPACITY)),
    ];
    compare(
        Stage::Entry,
        &premises,
        rule.enter,
        state(C0, C0, PrefixExpr::Empty),
    )?;
    let e = rule.enter;
    let mut goals = Vec::from(same(e.len, e.attempts));
    goals.extend([
        Fact::Le(e.len, e.limit),
        Fact::Le(e.limit, e.cap),
        Fact::Le(e.cap, e.limit),
    ]);
    prove(Stage::Entry, &premises, &goals)
}

fn check_guard(rule: &ReadLoopRule) -> Result<(), RuleFailure> {
    if !prior_guard(rule.guard) {
        return Err(RuleFailure::WrongRelation(Stage::Guard));
    }
    let (a, b) = match rule.guard {
        Fact::Lt(a, b) | Fact::Le(a, b) => (a, b),
    };
    let mut premises = header();
    prove(
        Stage::Guard,
        &premises,
        &[
            Fact::Le(a, Number::Constant(u64::MAX)),
            Fact::Le(b, Number::Constant(u64::MAX)),
        ],
    )?;
    premises.push(rule.guard);
    prove(Stage::Guard, &premises, &[Fact::Lt(LEN, LIMIT)])?;
    *premises.last_mut().unwrap() = Fact::Lt(LEN, LIMIT);
    prove(Stage::Guard, &premises, &[rule.guard])
}

fn check_edge(edge: &ReadEdge) -> Result<(), RuleFailure> {
    let stage = match edge.response {
        Response::Data => Stage::Data,
        Response::Eof => Stage::Eof,
        Response::Error => Stage::Error,
    };
    let expected = read_edge(edge.response);
    if edge.next != expected.next || edge.destination_byte != expected.destination_byte {
        return Err(RuleFailure::WrongRelation(stage));
    }
    let mut premises = header();
    premises.push(Fact::Lt(LEN, LIMIT));
    premises.push(Fact::Le(
        READ_BYTE,
        Number::Constant(match edge.response {
            Response::Data => 255,
            Response::Eof | Response::Error => 0,
        }),
    ));
    compare(stage, &premises, edge.after, expected.after)?;
    let post = edge.after;
    // Every read attempt must fit the declared bound regardless of status.
    prove(
        stage,
        &premises,
        &[
            Fact::Le(post.attempts, post.limit),
            Fact::Le(post.cap, post.limit),
            Fact::Le(post.limit, post.cap),
        ],
    )?;
    if edge.response == Response::Data {
        // The push always fits: no implicit reserve or false-push branch.
        // Len remains equal to attempts on the unique recurrent branch.
        // Since attempts strictly increases and stays <= N, N-attempts is
        // a natural decreasing measure whenever the host operation returns.
        let mut goals = Vec::from(same(post.len, post.attempts));
        goals.extend([
            Fact::Lt(LEN, CAPACITY),
            Fact::Le(post.len, post.limit),
            Fact::Le(post.len, post.cap),
            Fact::Lt(ATTEMPTS, post.attempts),
            Fact::Le(post.limit, post.cap),
        ]);
        prove(stage, &premises, &goals)?;
    }
    Ok(())
}

fn check_exhausted(rule: &ReadLoopRule) -> Result<(), RuleFailure> {
    let mut premises = header();
    premises.push(complement(rule.guard));
    compare(
        Stage::Exhausted,
        &premises,
        rule.exhausted,
        state(LEN, ATTEMPTS, PrefixExpr::Prior),
    )?;
    prove(
        Stage::Exhausted,
        &premises,
        &[
            Fact::Le(LIMIT, LEN),
            Fact::Le(LEN, LIMIT),
            Fact::Le(rule.exhausted.attempts, LIMIT),
            Fact::Le(rule.exhausted.cap, LIMIT),
            Fact::Le(LIMIT, rule.exhausted.cap),
        ],
    )
}

/// Check the local rule, conditional on entry pre-reservation and typed
/// frame prerequisites. This never grants a VerifiedProgram or a
/// VerifiedByteBuffer. In particular it does not prove that a real CFG
/// implements the rule, that the external read returns, or that a native
/// output matches the ghost observations. A future CFG verifier must
/// establish those premises and cleanup independently.
pub fn check_rule(rule: &ReadLoopRule) -> Result<(), RuleFailure> {
    if rule.reads.len() != 3 {
        return Err(RuleFailure::WrongRelation(Stage::Responses));
    }
    for response in [Response::Data, Response::Eof, Response::Error] {
        if rule.reads.iter().filter(|e| e.response == response).count() != 1 {
            return Err(RuleFailure::WrongRelation(Stage::Responses));
        }
    }
    check_entry(rule)?;
    check_guard(rule)?;
    for edge in &rule.reads {
        check_edge(edge)?;
    }
    check_exhausted(rule)
}

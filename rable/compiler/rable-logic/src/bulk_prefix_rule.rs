//! Local symbolic induction rule for the first bulk stdin read pilot.
//! Not source, general MIR, or native admission. All numeric proofs use
//! the existing independently replayed linear contradiction certificates.
use crate::{linear, vec_contract::MAX_CAPACITY};
use std::fmt::Write;

pub const MAX_BULK_BOUND: u64 = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Symbol {
    Len,
    Requests,
    Cap,
    Limit,
    Requested,
    Count,
}

impl Symbol {
    fn name(self) -> &'static str {
        match self {
            Self::Len => "len",
            Self::Requests => "requests",
            Self::Cap => "cap",
            Self::Limit => "limit",
            Self::Requested => "requested",
            Self::Count => "count",
        }
    }

    fn prior(self) -> bool {
        !matches!(self, Self::Requested | Self::Count)
    }
}

/// Small closed typed arithmetic grammar. Addition and subtraction denote
/// mathematical integers; separate fit obligations justify actual u64 ops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr {
    Constant(u64),
    Value(Symbol),
    Add(Symbol, Symbol),
    Sub(Symbol, Symbol),
    Inc(Symbol),
}

impl Expr {
    fn render(self) -> String {
        match self {
            Self::Constant(n) => n.to_string(),
            Self::Value(s) => s.name().into(),
            Self::Add(a, b) => format!("(+ {} {})", a.name(), b.name()),
            Self::Sub(a, b) => format!("(- {} {})", a.name(), b.name()),
            Self::Inc(s) => format!("(+ {} 1)", s.name()),
        }
    }

    fn prior(self) -> bool {
        match self {
            Self::Constant(_) => true,
            Self::Value(s) | Self::Inc(s) => s.prior(),
            Self::Add(a, b) | Self::Sub(a, b) => a.prior() && b.prior(),
        }
    }
}

use Expr::{Constant as C, Value as V};
use Symbol::{Cap, Count, Len, Limit, Requested, Requests};
const L: Expr = V(Len);
const R: Expr = V(Requests);
const N: Expr = V(Limit);
const CAP: Expr = V(Cap);
const REQ: Expr = V(Requested);
const K: Expr = V(Count);
const REMAINING: Expr = Expr::Sub(Limit, Len);
const NEXT_LEN: Expr = Expr::Add(Len, Count);
const NEXT_REQUEST: Expr = Expr::Inc(Requests);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guard {
    Lt(Expr, Expr),
    Le(Expr, Expr),
}

#[derive(Clone, Copy)]
enum Fact {
    Lt(Expr, Expr),
    Le(Expr, Expr),
    Eq(Expr, Expr),
}
use Fact::{Eq, Le, Lt};

impl Fact {
    fn render(self) -> String {
        let (op, a, b) = match self {
            Self::Lt(a, b) => ("<", a, b),
            Self::Le(a, b) => ("<=", a, b),
            Self::Eq(a, b) => ("=", a, b),
        };
        format!("({op} {} {})", a.render(), b.render())
    }
}
impl Guard {
    fn operands(self) -> (Expr, Expr) {
        match self {
            Self::Lt(a, b) | Self::Le(a, b) => (a, b),
        }
    }
    fn fact(self) -> Fact {
        match self {
            Self::Lt(a, b) => Lt(a, b),
            Self::Le(a, b) => Le(a, b),
        }
    }
    fn negated(self) -> Fact {
        match self {
            Self::Lt(a, b) => Le(b, a),
            Self::Le(a, b) => Lt(b, a),
        }
    }
}

/// The entire initialized content and successful-read byte projection are
/// the same arbitrary P at a header. FreshBlock denotes one arbitrary
/// finite byte sequence Q of exactly its declared host count. There is no
/// separate unconstrained buffer block, so a single FreshBlock must be
/// appended to both expressions. No sample values for Q enter the proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prefix {
    Empty,
    Prior,
    AppendFreshBlock { length: Expr },
    AppendLiteralByte(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame {
    Preserved,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub len: Expr,
    pub requests: Expr,
    pub cap: Expr,
    pub limit: Expr,
    pub initialized: Prefix,
    pub successful_bytes: Prefix,
    pub owner_frame: Frame,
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
pub struct ResponseEdge {
    pub response: Response,
    pub next: Next,
    pub actual: Expr,
    pub status: u8,
    pub after: State,
}

#[derive(Clone, Debug)]
pub struct BulkRule {
    pub enter: State,
    pub guard: Guard,
    pub requested: Expr,
    pub responses: Vec<ResponseEdge>,
    pub exhausted: State,
}

fn state(len: Expr, requests: Expr, prefix: Prefix) -> State {
    State {
        len,
        requests,
        cap: CAP,
        limit: N,
        initialized: prefix,
        successful_bytes: prefix,
        owner_frame: Frame::Preserved,
    }
}
fn edge(response: Response) -> ResponseEdge {
    match response {
        Response::Data => ResponseEdge {
            response,
            next: Next::Header,
            actual: K,
            status: 0,
            after: state(
                NEXT_LEN,
                NEXT_REQUEST,
                Prefix::AppendFreshBlock { length: K },
            ),
        },
        Response::Eof => ResponseEdge {
            response,
            next: Next::StopEof,
            actual: C(0),
            status: 1,
            after: state(L, NEXT_REQUEST, Prefix::Prior),
        },
        Response::Error => ResponseEdge {
            response,
            next: Next::StopError,
            actual: C(0),
            status: 2,
            after: state(L, NEXT_REQUEST, Prefix::Prior),
        },
    }
}

/// Candidate rule for exact remaining-byte requests. Its proof is checked
/// separately; this constructor does not authorize an arbitrary loop.
pub fn bounded_bulk_read() -> BulkRule {
    BulkRule {
        enter: state(C(0), C(0), Prefix::Empty),
        guard: Guard::Lt(L, N),
        requested: REMAINING,
        responses: [Response::Data, Response::Eof, Response::Error]
            .into_iter()
            .map(edge)
            .collect(),
        exhausted: state(L, R, Prefix::Prior),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Entry,
    Guard,
    Request,
    Data,
    Eof,
    Error,
    Exhausted,
    Responses,
    Probe,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// A feasible valuation falsifies a numeric requirement.
    Refuted(Stage),
    /// The candidate changes a required exact primitive relation.
    WrongRelation(Stage),
    /// Resource/unsupported or incomplete arithmetic proof.
    Unknown(Stage),
}

fn header() -> Vec<Fact> {
    vec![
        Le(R, L),
        Le(L, N),
        Eq(N, CAP),
        Le(N, C(MAX_BULK_BOUND)),
        Le(CAP, C(MAX_CAPACITY)),
        Le(C(0), REMAINING),
    ]
}
fn fit(e: Expr) -> [Fact; 2] {
    [Le(C(0), e), Le(e, C(u64::MAX))]
}

// Each finite valuation demonstrates feasibility or provides a
// counterexample only. Universal proof still requires replay. Columns are
// Len, Requests, Cap, Limit, Requested, Count. Partial counts and fewer
// requests than successful bytes are included.
const WITNESSES: &[[u64; 6]] = &[
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 1, 0],
    [0, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 0, 0],
    [0, 0, 3, 3, 3, 0],
    [0, 0, 3, 3, 3, 1],
    [0, 0, 3, 3, 3, 2],
    [0, 0, 3, 3, 3, 3],
    [2, 1, 3, 3, 1, 0],
    [2, 1, 3, 3, 1, 1],
    [3, 1, 3, 3, 0, 0],
    [4095, 1024, 4096, 4096, 1, 1],
    [4095, 4095, 4096, 4096, 1, 0],
    [4096, 4096, 4096, 4096, 0, 0],
];

fn prove(stage: Stage, facts: &[Fact], goals: &[Fact]) -> Result<(), Failure> {
    prove_with_witnesses(stage, facts, goals, WITNESSES)
}

fn prove_with_witnesses(
    stage: Stage,
    facts: &[Fact],
    goals: &[Fact],
    witnesses: &[[u64; 6]],
) -> Result<(), Failure> {
    if facts.len() > 32 || goals.len() > 16 {
        return Err(Failure::Unknown(stage));
    }
    let symbols = [Len, Requests, Cap, Limit, Requested, Count];
    let mut assumptions = String::new();
    for s in symbols {
        writeln!(assumptions, "(declare-const {} Int)", s.name()).unwrap();
    }
    for s in symbols {
        writeln!(
            assumptions,
            "(assert (<= 0 {}))\n(assert (<= {} {}))",
            s.name(),
            s.name(),
            u64::MAX
        )
        .unwrap();
    }
    for f in facts {
        writeln!(assumptions, "(assert {})", f.render()).unwrap();
    }
    let premise_query = format!("{assumptions}(check-sat)");
    let mut feasible = Vec::new();
    for witness in witnesses {
        let model: Vec<_> = symbols
            .iter()
            .zip(witness)
            .map(|(s, n)| (s.name().to_owned(), n.to_string()))
            .collect();
        if linear::check_query_model(&premise_query, &model).is_ok() {
            feasible.push(model);
        }
    }
    if feasible.is_empty() {
        return Err(Failure::Unknown(stage));
    }
    let mut unknown = false;
    for goal in goals {
        let query = format!("{assumptions}(assert (not {}))\n(check-sat)", goal.render());
        if feasible
            .iter()
            .any(|w| linear::check_query_model(&query, w).is_ok())
        {
            return Err(Failure::Refuted(stage));
        }
        if linear::certify_query(&query).is_err() {
            unknown = true;
        }
    }
    if unknown {
        Err(Failure::Unknown(stage))
    } else {
        Ok(())
    }
}

fn compare(stage: Stage, premises: &[Fact], actual: State, expected: State) -> Result<(), Failure> {
    if actual.initialized != expected.initialized
        || actual.successful_bytes != expected.successful_bytes
        || actual.owner_frame != expected.owner_frame
    {
        return Err(Failure::WrongRelation(stage));
    }
    prove(
        stage,
        premises,
        &[
            Eq(actual.len, expected.len),
            Eq(actual.requests, expected.requests),
            Eq(actual.cap, expected.cap),
            Eq(actual.limit, expected.limit),
        ],
    )
}

fn entry(rule: &BulkRule) -> Result<(), Failure> {
    let premises = [
        Eq(CAP, N),
        Le(N, C(MAX_BULK_BOUND)),
        Le(CAP, C(MAX_CAPACITY)),
    ];
    compare(
        Stage::Entry,
        &premises,
        rule.enter,
        state(C(0), C(0), Prefix::Empty),
    )?;
    let e = rule.enter;
    prove(
        Stage::Entry,
        &premises,
        &[
            Le(e.requests, e.len),
            Le(e.len, e.limit),
            Eq(e.cap, e.limit),
            Le(e.cap, C(MAX_CAPACITY)),
        ],
    )
}

fn guarded(rule: &BulkRule) -> Result<(), Failure> {
    let (a, b) = rule.guard.operands();
    if !a.prior() || !b.prior() {
        return Err(Failure::WrongRelation(Stage::Guard));
    }
    let mut h = header();
    let mut goals = Vec::from(fit(a));
    goals.extend(fit(b));
    prove(Stage::Guard, &h, &goals)?;
    h.push(rule.guard.fact());
    prove(Stage::Guard, &h, &[Lt(L, N)])?;
    *h.last_mut().unwrap() = Lt(L, N);
    prove(Stage::Guard, &h, &[rule.guard.fact()])?;

    if !rule.requested.prior() {
        return Err(Failure::WrongRelation(Stage::Request));
    }
    // Check the concrete request computation BEFORE assuming the host's
    // requested/count relation. The pilot requests exactly N-len, once.
    let mut goals = Vec::from(fit(rule.requested));
    goals.extend([
        Lt(C(0), rule.requested),
        Le(rule.requested, Expr::Sub(Cap, Len)),
        Eq(rule.requested, REMAINING),
    ]);
    prove(Stage::Request, &h, &goals)
}

fn response(rule: &BulkRule, actual: &ResponseEdge) -> Result<(), Failure> {
    let stage = match actual.response {
        Response::Data => Stage::Data,
        Response::Eof => Stage::Eof,
        Response::Error => Stage::Error,
    };
    let expected = edge(actual.response);
    if actual.next != expected.next || actual.status != expected.status {
        return Err(Failure::WrongRelation(stage));
    }
    let mut h = header();
    h.extend([Lt(L, N), Eq(REQ, rule.requested)]);
    if actual.response == Response::Data {
        // Fresh arbitrary partial count, NOT equality to request.
        h.extend([Lt(C(0), K), Le(K, REQ)]);
    } else {
        h.push(Eq(K, C(0)));
    }
    prove(stage, &h, &[Eq(actual.actual, expected.actual)])?;
    compare(stage, &h, actual.after, expected.after)?;
    let post = actual.after;
    let mut goals = Vec::from(fit(post.len));
    goals.extend(fit(post.requests));
    goals.extend([
        Le(post.requests, N),
        Le(post.len, N),
        Eq(post.cap, N),
        Eq(post.limit, N),
    ]);
    if actual.response == Response::Data {
        // Every back edge satisfies requests<=successful bytes, because
        // k>=1. Fixed N and strictly increasing len imply N-len decreases
        // in the naturals. This is conditional on a normal host response.
        goals.extend([
            Le(post.requests, post.len),
            Lt(L, post.len),
            Le(post.len, post.cap),
        ]);
    }
    prove(stage, &h, &goals)
}

fn exhausted(rule: &BulkRule) -> Result<(), Failure> {
    let mut h = header();
    h.push(rule.guard.negated());
    compare(
        Stage::Exhausted,
        &h,
        rule.exhausted,
        state(L, R, Prefix::Prior),
    )?;
    prove(
        Stage::Exhausted,
        &h,
        &[Eq(L, N), Le(rule.exhausted.requests, N)],
    )
}

/// Check exactly this local rule, conditional on successful pre-reservation,
/// no active loans and no other owner effects in the loop. The induction
/// state B=P, requests<=len and exact cap=N, the operation-frame equations
/// and each arithmetic obligation are enforced. No success is granted for
/// an omitted host response, budget exhaustion or a mere passing example.
/// A future proof gate must bind the rule to actual typed CFG instructions,
/// reject unsupported clauses, and separately check reserve denial and
/// normal-return cleanup. The rule cannot construct a native token.
pub fn check_rule(rule: &BulkRule) -> Result<(), Failure> {
    if rule.responses.len() != 3
        || [Response::Data, Response::Eof, Response::Error]
            .iter()
            .any(|r| rule.responses.iter().filter(|e| e.response == *r).count() != 1)
    {
        return Err(Failure::WrongRelation(Stage::Responses));
    }
    entry(rule)?;
    guarded(rule)?;
    for e in &rule.responses {
        response(rule, e)?;
    }
    exhausted(rule)
}

/// The separate terminal probe after a full main prefix. Its spare capacity
/// is independent of the main Cap symbol. All numeric claims are replayed;
/// witnesses establish consistency, never a universal result.
pub(crate) fn check_full_probe(
    requested: u64,
    probe_capacity: u64,
    probe_initialized: u64,
    data_count: u64,
) -> Result<(), Failure> {
    const FULL_WITNESSES: &[[u64; 6]] = &[
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1, 1],
        [1, 1, 1, 1, 1, 0],
        [1, 1, 1, 1, 1, 1],
        [3, 1, 3, 3, 1, 1],
        [4096, 4096, 4096, 4096, 1, 0],
        [4096, 4096, 4096, 4096, 1, 1],
    ];
    let spare = probe_capacity
        .checked_sub(probe_initialized)
        .ok_or(Failure::WrongRelation(Stage::Probe))?;
    let mut full = header();
    full.extend([Eq(L, N), Eq(REQ, C(requested))]);
    // The request and count increment are justified before assuming a
    // response, independent of whether the successful byte exists.
    let mut goals = Vec::from(fit(NEXT_REQUEST));
    goals.extend([
        Lt(C(0), REQ),
        Eq(REQ, C(1)),
        Le(REQ, C(spare)),
        Le(NEXT_REQUEST, Expr::Inc(Limit)),
        Le(Expr::Inc(Limit), C(MAX_BULK_BOUND + 1)),
    ]);
    prove_with_witnesses(Stage::Probe, &full, &goals, FULL_WITNESSES)?;
    let mut data = full.clone();
    data.extend([Lt(C(0), K), Le(K, REQ)]);
    prove_with_witnesses(
        Stage::Probe,
        &data,
        &[Eq(K, C(data_count)), Eq(K, C(1)), Le(K, C(spare))],
        FULL_WITNESSES,
    )?;
    full.push(Eq(K, C(0)));
    prove_with_witnesses(
        Stage::Probe,
        &full,
        &[Eq(K, C(0)), Le(NEXT_REQUEST, Expr::Inc(Limit))],
        FULL_WITNESSES,
    )
}

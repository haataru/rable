//! Private source/ABI plan for the original implicit byte-buffer CFG proof.
//! Unlike the typed Text Graph, source locals keep one opaque token or the
//! live empty sentinel. Original checker and existing independent exhaustive
//! reference retain authority. No ELF, host process, public or default route.
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
use rable_logic::VerifiedByteBuffer;
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
use rable_mir::ownership::byte_buffer as ir;
#[cfg(any(
    test,
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-original-byte-model"
))]
use rable_mir::ownership::byte_buffer::BufferFunction;
use rable_mir::ownership::byte_buffer::{Exit, LocalType, Op, Operand};
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
use rable_semantics::byte_buffer_cfg::Exploration;
use std::collections::BTreeSet;
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
use std::collections::VecDeque;
type R<T> = Result<T, String>;
const CAP: u64 = 1024 * 1024;
const LIMIT: u64 = 0u64.wrapping_sub(1);
const DENIED: u64 = 0u64.wrapping_sub(7);
const FULL: u64 = 0u64.wrapping_sub(4);
fn err(s: &str) -> String {
    format!("implicit byte owner O0: {s}")
}

/// The exact native word kinds are distinct from source scalar roles.
/// No raw pointer, file capability, or typed-graph owner packet is present.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Wire {
    Capacity,
    Handle,
    Byte,
    Index,
    Count,
    Start,
    HandleOrDenial,
    Status,
    ByteOrError,
    CountOrError,
    BoolOrError,
    StdinResponse,
    WriteResponse,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Runtime {
    New,
    Grow,
    Push,
    Read,
    Len,
    Cap,
    Release,
    Utf8,
    Append,
    ReadStdin,
    WriteStdout,
}
impl Runtime {
    pub(super) fn signature(self) -> (&'static str, &'static [Wire], Wire) {
        use Wire::*;
        match self {
            Self::New => ("rable_buffer_new", &[Capacity], HandleOrDenial),
            Self::Grow => ("rable_buffer_grow", &[Handle, Capacity], Status),
            Self::Push => ("rable_buffer_push", &[Handle, Byte], Status),
            Self::Read => ("rable_buffer_read", &[Handle, Index], ByteOrError),
            Self::Len => ("rable_buffer_len", &[Handle], CountOrError),
            Self::Cap => ("rable_buffer_cap", &[Handle], CountOrError),
            Self::Release => ("rable_buffer_release", &[Handle], Status),
            Self::Utf8 => ("rable_buffer_utf8_valid", &[Handle], BoolOrError),
            Self::Append => (
                "rable_buffer_append_from",
                &[Handle, Handle, Start, Count],
                Status,
            ),
            Self::ReadStdin => ("rable_io_read_byte", &[], StdinResponse),
            Self::WriteStdout => ("rable_io_write_byte", &[Byte], WriteResponse),
        }
    }
}
/// Three disjoint, caller-owned scalar scratch words. These are never source
/// locals, owner identities, addresses, or output pointers. On each call,
/// copy the actual argument words before calling; result captured once.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Scratch {
    Reply,
    Count,
    FreshToken,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Cell {
    Local(usize),
    Temp(Scratch),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Value {
    Cell(Cell),
    Literal(u64),
}
fn l(id: usize) -> Cell {
    Cell::Local(id)
}
fn t(id: Scratch) -> Cell {
    Cell::Temp(id)
}
fn local(id: usize) -> Value {
    Value::Cell(l(id))
}
fn temp(id: Scratch) -> Value {
    Value::Cell(t(id))
}
fn n(word: u64) -> Value {
    Value::Literal(word)
}
fn operand(v: Operand) -> Value {
    match v {
        Operand::Local(i) => local(i),
        Operand::U64(v) => n(v),
        Operand::U8(v) => n(v.into()),
        Operand::Bool(v) => n(v.into()),
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Predicate {
    Eq(Value, Value),
    UnsignedLe(Value, Value),
    PositiveSigned(Value),
    OneOf(Value, Vec<u64>),
}
fn zero(v: Value) -> Predicate {
    Predicate::Eq(v, n(0))
}
fn known(v: Value, choices: &[u64]) -> Predicate {
    Predicate::OneOf(v, choices.into())
}
fn upper(v: Value, m: u64) -> Predicate {
    Predicate::UnsignedLe(v, n(m))
}

/// Every controller step is an exact word-level recipe. A failed Guard has
/// no ordinary successor. Choose lists are ordered; nested choices are local
/// control flow, distinct from an original source edge. Retag emits no code.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Step {
    Store(Cell, Value),
    Bool(Cell, Predicate),
    Guard(Predicate),
    Call {
        runtime: Runtime,
        args: Vec<Value>,
        out: Scratch,
    },
    Choose {
        condition: Predicate,
        yes: Vec<Step>,
        no: Vec<Step>,
    },
    Retag {
        owner: usize,
        to_text: bool,
    },
    Goto(usize),
    Return(Value),
}
fn store(id: usize, v: Value) -> Step {
    Step::Store(l(id), v)
}
fn choose(condition: Predicate, yes: Vec<Step>, no: Vec<Step>) -> Step {
    Step::Choose { condition, yes, no }
}
fn call(runtime: Runtime, args: &[Value], out: Scratch) -> Step {
    Step::Call {
        runtime,
        args: args.into(),
        out,
    }
}
fn bool_result(id: usize, v: Value) -> Step {
    Step::Bool(l(id), zero(v))
}
fn reserve(owner: usize, capacity: Value, success: usize) -> Vec<Step> {
    let tok = local(owner);
    let r = temp(Scratch::Reply);
    let c = temp(Scratch::Count);
    vec![choose(
        zero(tok),
        vec![choose(
            zero(capacity),
            vec![store(success, n(1))],
            vec![
                call(Runtime::New, &[capacity], Scratch::Reply),
                choose(
                    Predicate::PositiveSigned(r),
                    vec![store(owner, r), store(success, n(1))],
                    vec![
                        Step::Guard(known(r, &[LIMIT, DENIED])),
                        store(success, n(0)),
                    ],
                ),
            ],
        )],
        vec![
            call(Runtime::Cap, &[tok], Scratch::Count),
            Step::Guard(Predicate::PositiveSigned(c)),
            Step::Guard(upper(c, CAP)),
            choose(
                Predicate::UnsignedLe(capacity, c),
                vec![store(success, n(1))],
                vec![
                    call(Runtime::Grow, &[tok, capacity], Scratch::Reply),
                    Step::Guard(known(r, &[0, LIMIT, DENIED])),
                    bool_result(success, r),
                ],
            ),
        ],
    )]
}
fn append(dst: usize, src: usize, success: usize) -> Vec<Step> {
    let source = local(src);
    let target = local(dst);
    let count = temp(Scratch::Count);
    let fresh = temp(Scratch::FreshToken);
    let reply = temp(Scratch::Reply);
    vec![choose(
        zero(source),
        vec![store(success, n(1))],
        vec![
            call(Runtime::Len, &[source], Scratch::Count),
            Step::Guard(upper(count, CAP)),
            choose(
                zero(count),
                vec![store(success, n(1))],
                vec![choose(
                    zero(target),
                    vec![
                        call(Runtime::New, &[count], Scratch::FreshToken),
                        choose(
                            Predicate::PositiveSigned(fresh),
                            vec![
                                call(
                                    Runtime::Append,
                                    &[fresh, source, n(0), count],
                                    Scratch::Reply,
                                ),
                                Step::Guard(zero(reply)),
                                store(dst, fresh),
                                store(success, n(1)),
                            ],
                            vec![
                                Step::Guard(known(fresh, &[LIMIT, DENIED])),
                                store(success, n(0)),
                            ],
                        ),
                    ],
                    vec![
                        call(
                            Runtime::Append,
                            &[target, source, n(0), count],
                            Scratch::Reply,
                        ),
                        Step::Guard(known(reply, &[0, LIMIT, DENIED])),
                        bool_result(success, reply),
                    ],
                )],
            ),
        ],
    )]
}
pub(super) fn op_steps(op: &Op) -> R<Vec<Step>> {
    let reply = temp(Scratch::Reply);
    Ok(match *op {
        Op::Assign { dest, value } => vec![store(dest, operand(value))],
        Op::Eq { dest, left, right } => vec![Step::Bool(
            l(dest),
            Predicate::Eq(operand(left), operand(right)),
        )],
        Op::Empty { owner } => vec![store(owner, n(0))],
        Op::ReserveTo {
            owner,
            capacity,
            success,
        } => reserve(owner, operand(capacity), success),
        Op::Push {
            owner,
            byte,
            success,
        } => vec![choose(
            zero(local(owner)),
            vec![store(success, n(0))],
            vec![
                call(
                    Runtime::Push,
                    &[local(owner), operand(byte)],
                    Scratch::Reply,
                ),
                Step::Guard(known(reply, &[0, FULL])),
                bool_result(success, reply),
            ],
        )],
        Op::Len { owner, dest } => vec![choose(
            zero(local(owner)),
            vec![store(dest, n(0))],
            vec![
                call(Runtime::Len, &[local(owner)], Scratch::Reply),
                Step::Guard(upper(reply, CAP)),
                store(dest, reply),
            ],
        )],
        Op::Utf8Valid { owner, dest } => vec![choose(
            zero(local(owner)),
            vec![store(dest, n(1))],
            vec![
                call(Runtime::Utf8, &[local(owner)], Scratch::Reply),
                Step::Guard(upper(reply, 1)),
                store(dest, reply),
            ],
        )],
        Op::IntoText { owner } => vec![Step::Retag {
            owner,
            to_text: true,
        }],
        Op::IntoBytes { owner } => vec![Step::Retag {
            owner,
            to_text: false,
        }],
        Op::AppendOwner { dst, src, success } => {
            if dst == src {
                return Err(err("append roles alias"));
            }
            append(dst, src, success)
        }
        Op::At { owner, index, dest } => vec![
            call(
                Runtime::Read,
                &[local(owner), operand(index)],
                Scratch::Reply,
            ),
            Step::Guard(upper(reply, 255)),
            store(dest, reply),
        ],
        Op::Drop { owner } => vec![
            choose(
                zero(local(owner)),
                vec![],
                vec![
                    call(Runtime::Release, &[local(owner)], Scratch::Reply),
                    Step::Guard(zero(reply)),
                ],
            ),
            store(owner, n(0)),
        ],
        Op::ReadStdinByte { byte, status } => vec![
            call(Runtime::ReadStdin, &[], Scratch::Reply),
            Step::Guard(upper(reply, 257)),
            choose(
                upper(reply, 255),
                vec![store(byte, reply), store(status, n(0))],
                vec![
                    store(byte, n(0)),
                    choose(
                        Predicate::Eq(reply, n(256)),
                        vec![store(status, n(1))],
                        vec![store(status, n(2))],
                    ),
                ],
            ),
        ],
        Op::WriteStdoutByte { byte, success } => vec![
            call(Runtime::WriteStdout, &[operand(byte)], Scratch::Reply),
            Step::Guard(known(reply, &[0, LIMIT])),
            bool_result(success, reply),
        ],
        Op::PathValid { .. } | Op::FileReadInto { .. } | Op::FileClose { .. } => {
            return Err(err("file profile not admitted"));
        }
    })
}
pub(super) fn exit_steps(exit: &Exit) -> R<Vec<Step>> {
    let r = temp(Scratch::Reply);
    Ok(match *exit {
        Exit::Goto(next) => vec![Step::Goto(next)],
        Exit::Branch {
            condition,
            then_block,
            else_block,
        } => vec![choose(
            zero(operand(condition)),
            vec![Step::Goto(else_block)],
            vec![Step::Goto(then_block)],
        )],
        Exit::TryIntoText {
            owner,
            ok_block,
            err_block,
        } => vec![choose(
            zero(local(owner)),
            vec![
                Step::Retag {
                    owner,
                    to_text: true,
                },
                Step::Goto(ok_block),
            ],
            vec![
                call(Runtime::Utf8, &[local(owner)], Scratch::Reply),
                Step::Guard(upper(r, 1)),
                choose(
                    zero(r),
                    vec![Step::Goto(err_block)],
                    vec![
                        Step::Retag {
                            owner,
                            to_text: true,
                        },
                        Step::Goto(ok_block),
                    ],
                ),
            ],
        )],
        Exit::Return(value) => vec![Step::Return(value.map_or(n(0), operand))],
        Exit::TryOpenReadonly { .. } => return Err(err("file exit not admitted")),
    })
}
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
fn successors(exit: &Exit) -> R<[Option<usize>; 2]> {
    Ok(match *exit {
        Exit::Goto(n) => [Some(n), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        Exit::TryIntoText {
            ok_block,
            err_block,
            ..
        } => [Some(ok_block), Some(err_block)],
        Exit::Return(_) => [None, None],
        Exit::TryOpenReadonly { .. } => return Err(err("file exit not admitted")),
    })
}
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
fn order(f: &BufferFunction) -> R<Vec<usize>> {
    let mut incoming = vec![0usize; f.blocks.len()];
    for block in &f.blocks {
        for to in successors(&block.exit)?.into_iter().flatten() {
            *incoming.get_mut(to).ok_or_else(|| err("invalid edge"))? += 1;
        }
    }
    let mut q: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, &n)| (n == 0).then_some(id))
        .collect();
    let (mut seen, mut visited) = (BTreeSet::from([f.entry]), 0);
    let mut out = vec![];
    while let Some(id) = q.pop_front() {
        visited += 1;
        let live = seen.contains(&id);
        if live {
            out.push(id);
        }
        for to in successors(&f.blocks[id].exit)?.into_iter().flatten() {
            if live {
                seen.insert(to);
            }
            incoming[to] -= 1;
            if incoming[to] == 0 {
                q.push_back(to);
            }
        }
    }
    if visited != f.blocks.len() || out.first() != Some(&f.entry) {
        return Err(err("cyclic or malformed source entry"));
    }
    Ok(out)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(any(
    test,
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-original-byte-model"
))]
pub(super) enum Origin<'p> {
    Op {
        block: usize,
        index: usize,
        source: &'p Op,
    },
    Exit {
        block: usize,
        source: &'p Exit,
    },
}
#[derive(Debug, Eq, PartialEq)]
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
pub(super) struct Packet<'p> {
    pub(super) origin: Origin<'p>,
    pub(super) steps: Vec<Step>,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Layout {
    pub(super) locals: Vec<LocalType>,
    pub(super) scratch: [usize; 3],
    pub(super) frame_bytes: usize,
}
impl Layout {
    #[cfg(any(
        test,
        feature = "own-o0-file-buffer-model",
        feature = "own-o0-original-byte-model"
    ))]
    pub(super) fn new(f: &BufferFunction) -> Self {
        let len = f.locals.len();
        let slots = len + 3;
        Self {
            locals: f.locals.clone(),
            scratch: [len, len + 1, len + 2],
            frame_bytes: (slots * 8 + 15) & !15,
        }
    }
    fn slot(&self, cell: Cell) -> R<usize> {
        match cell {
            Cell::Local(i) if i < self.locals.len() => Ok(i),
            Cell::Temp(i) => Ok(self.scratch[i as usize]),
            _ => Err(err("cell outside frame")),
        }
    }
    pub(super) fn displacement(&self, cell: Cell) -> R<i32> {
        Ok(-i32::try_from((self.slot(cell)? + 1) * 8)
            .map_err(|_| err("frame displacement overflow"))?)
    }
}
#[derive(Debug, Eq, PartialEq)]
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
pub(super) struct RuntimeNeeds {
    pub(super) buffer: bool,
    pub(super) utf8: bool,
    pub(super) bulk: bool,
    pub(super) io: bool,
}
#[derive(Debug, Eq, PartialEq)]
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
pub(super) struct Payload<'p> {
    pub(super) layout: Layout,
    pub(super) order: Vec<usize>,
    pub(super) packets: Vec<Packet<'p>>,
    pub(super) imports: BTreeSet<Runtime>,
    pub(super) needs: RuntimeNeeds,
}
pub(super) fn scan(steps: &[Step], imports: &mut BTreeSet<Runtime>) -> R<()> {
    for step in steps {
        match step {
            Step::Call { runtime, args, .. } => {
                if args.len() != runtime.signature().1.len() {
                    return Err(err("runtime arity differs"));
                }
                imports.insert(*runtime);
            }
            Step::Choose { yes, no, .. } => {
                scan(yes, imports)?;
                scan(no, imports)?;
            }
            _ => {}
        }
    }
    Ok(())
}
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
fn payload(proof: &VerifiedByteBuffer) -> R<Payload<'_>> {
    let f = proof.function();
    if !f.params.is_empty()
        || f.blocks.len() > 256
        || f.locals.len() > 256
        || f.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > 4096
        || f.locals.contains(&LocalType::File)
    {
        return Err(err("outside original buffer-only native bounds"));
    }
    ir::check_multi(f).map_err(|why| format!("implicit byte owner structural: {why:?}"))?;
    // Reject unsupported file operations even in unreachable stored blocks.
    for b in &f.blocks {
        let _ = exit_steps(&b.exit)?;
        for op in &b.ops {
            if matches!(
                op,
                Op::PathValid { .. } | Op::FileReadInto { .. } | Op::FileClose { .. }
            ) {
                return Err(err("file operation in stored graph"));
            }
        }
    }
    let order = order(f)?;
    let mut packets = vec![];
    let mut imports = BTreeSet::new();
    for &block in &order {
        for (index, source) in f.blocks[block].ops.iter().enumerate() {
            let steps = op_steps(source)?;
            scan(&steps, &mut imports)?;
            packets.push(Packet {
                origin: Origin::Op {
                    block,
                    index,
                    source,
                },
                steps,
            });
        }
        let source = &f.blocks[block].exit;
        let steps = exit_steps(source)?;
        scan(&steps, &mut imports)?;
        packets.push(Packet {
            origin: Origin::Exit { block, source },
            steps,
        });
    }
    let needs = RuntimeNeeds {
        buffer: imports
            .iter()
            .any(|r| !matches!(r, Runtime::ReadStdin | Runtime::WriteStdout)),
        utf8: imports.contains(&Runtime::Utf8),
        bulk: imports.contains(&Runtime::Append),
        io: imports.contains(&Runtime::ReadStdin) || imports.contains(&Runtime::WriteStdout),
    };
    Ok(Payload {
        layout: Layout::new(f),
        order,
        packets,
        imports,
        needs,
    })
}
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
pub(super) struct Plan<'p> {
    proof: &'p VerifiedByteBuffer,
    reference: Exploration,
    payload: Payload<'p>,
}
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
impl<'p> Plan<'p> {
    pub(super) fn payload(&self) -> &Payload<'p> {
        &self.payload
    }
    pub(super) fn prepare(proof: &'p VerifiedByteBuffer) -> R<Self> {
        let payload = payload(proof)?;
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_multi(proof.function(), 65_536)
                .map_err(|why| format!("implicit byte reference: {why:?}"))?;
        proof
            .check_reference_observations(&reference)
            .map_err(|why| format!("implicit byte observation mismatch: {why:?}"))?;
        Ok(Self {
            proof,
            reference,
            payload,
        })
    }
    pub(super) fn check(&self, proof: &VerifiedByteBuffer) -> R<()> {
        if !std::ptr::eq(proof, self.proof) || payload(proof)? != self.payload {
            return Err(err("detached original source/step plan"));
        }
        proof
            .check_reference_observations(&self.reference)
            .map_err(|why| format!("implicit byte observation mismatch: {why:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const FIXTURES: [&str; 6] = [
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb"),
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/four-owners.rb"),
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/string-append.rb"),
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/string-roundtrip.rb"),
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/utf8-valid.rb"),
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/owning-result.rb"),
    ];
    fn proof(source: &str) -> VerifiedByteBuffer {
        let (f, allowed) = ir::lower_source_multi(&rable_syntax::parse(source).unwrap()).unwrap();
        rable_logic::verify_byte_buffer_multi(&f, &allowed).unwrap()
    }
    #[test]
    fn existing_implicit_owner_source_reference_and_exact_abi_plan() {
        for (i, source) in FIXTURES.iter().enumerate() {
            let p = proof(source);
            let plan = Plan::prepare(&p).unwrap();
            plan.check(&p).unwrap();
            assert!(plan.check(&proof(source)).is_err());
            assert!(plan.payload().needs.buffer);
            assert_eq!(plan.payload().needs.bulk, i == 2);
            assert_eq!(plan.payload().needs.utf8, matches!(i, 4 | 5));
            assert!(!plan.payload().needs.io);
            let len = p.function().locals.len();
            assert_eq!(
                plan.payload().layout.displacement(l(len - 1)).unwrap(),
                -(len as i32) * 8
            );
            assert_eq!(
                plan.payload()
                    .layout
                    .displacement(t(Scratch::FreshToken))
                    .unwrap(),
                -((len + 3) as i32) * 8
            );
            assert_eq!(plan.payload().layout.frame_bytes % 16, 0);
            for packet in &plan.payload().packets {
                match packet.origin {
                    Origin::Op {
                        block,
                        index,
                        source,
                    } => assert!(std::ptr::eq(source, &p.function().blocks[block].ops[index])),
                    Origin::Exit { block, source } => {
                        assert!(std::ptr::eq(source, &p.function().blocks[block].exit))
                    }
                }
            }
        }
    }
    #[test]
    fn append_fresh_denial_and_success_do_not_publish_wrong_token() {
        let out = append(0, 1, 2);
        let [Step::Choose { no, .. }] = out.as_slice() else {
            panic!("source sentinel")
        };
        let [
            Step::Call {
                runtime: Runtime::Len,
                out: Scratch::Count,
                ..
            },
            Step::Guard(_),
            Step::Choose { no, .. },
        ] = no.as_slice()
        else {
            panic!("source len")
        };
        let [Step::Choose { yes, no, .. }] = no.as_slice() else {
            panic!("destination sentinel")
        };
        assert_eq!(
            no,
            &vec![
                call(
                    Runtime::Append,
                    &[local(0), local(1), n(0), temp(Scratch::Count)],
                    Scratch::Reply
                ),
                Step::Guard(known(temp(Scratch::Reply), &[0, LIMIT, DENIED])),
                bool_result(2, temp(Scratch::Reply))
            ]
        );
        let [
            Step::Call {
                runtime: Runtime::New,
                out: Scratch::FreshToken,
                ..
            },
            Step::Choose { yes, no, .. },
        ] = yes.as_slice()
        else {
            panic!("fresh branch")
        };
        assert_eq!(
            no,
            &vec![
                Step::Guard(known(temp(Scratch::FreshToken), &[LIMIT, DENIED])),
                store(2, n(0))
            ]
        );
        assert_eq!(yes.last(), Some(&store(2, n(1))));
        assert_eq!(yes[1], Step::Guard(zero(temp(Scratch::Reply))));
        assert_eq!(yes[2], store(0, temp(Scratch::FreshToken)));
    }
    #[test]
    fn exact_original_runtime_symbol_catalog_and_no_stdio_file_confusion() {
        use Runtime::*;
        for (r, id) in [
            (New, 0),
            (Grow, 1),
            (Push, 2),
            (Read, 3),
            (Len, 5),
            (Cap, 6),
            (Release, 7),
        ] {
            let (name, args, _) = r.signature();
            assert_eq!((name, args.len()), crate::buffer_link::FUNCTIONS[id]);
        }
        let (n, a, _) = Utf8.signature();
        assert_eq!((n, a.len()), crate::buffer_link::UTF8_FUNCTION);
        let (n, a, _) = Append.signature();
        assert_eq!((n, a.len()), crate::buffer_link::APPEND_FUNCTION);
        for (r, id) in [(ReadStdin, 0), (WriteStdout, 1)] {
            let (n, a, _) = r.signature();
            assert_eq!((n, a.len()), crate::io_link::IO_FUNCTIONS[id]);
        }
        assert!(
            op_steps(&Op::AppendOwner {
                dst: 0,
                src: 0,
                success: 1
            })
            .is_err()
        );
        assert!(
            op_steps(&Op::FileClose {
                file: 0,
                success: 1
            })
            .is_err()
        );
    }
    #[test]
    fn original_stdio_and_empty_owner_composition_preserves_correlated_observations() {
        let source = include_str!("../../../rable-mir/tests/fixtures/stdio/echo-byte.rb");
        let combined = source
            .replace("effects [Io]", "effects [Io, Alloc]")
            .replace(
                "let mut byte:",
                "let mut v: Vec<u8> = vec_empty::<u8>(); vec_drop(v); let mut byte:",
            );
        let pure = proof(source);
        let owner = proof(&combined);
        let a = Plan::prepare(&pure).unwrap();
        let b = Plan::prepare(&owner).unwrap();
        assert_eq!(
            a.proof.observed_normal_observations(),
            b.proof.observed_normal_observations()
        );
        assert_eq!(a.reference.normal_paths(), b.reference.normal_paths());
        assert!(a.payload().needs.io && !a.payload().needs.buffer);
        assert!(b.payload().needs.io && b.payload().needs.buffer);
        assert_eq!(
            a.payload().imports,
            [Runtime::ReadStdin, Runtime::WriteStdout].into()
        );
        assert!(b.payload().imports.contains(&Runtime::Release));
        assert_eq!(a.payload().order.first(), Some(&pure.function().entry));
        let steps = op_steps(&Op::ReadStdinByte { byte: 0, status: 1 }).unwrap();
        assert_eq!(steps[1], Step::Guard(upper(temp(Scratch::Reply), 257)));
        assert!(matches!(steps[2], Step::Choose { .. }));
    }
}

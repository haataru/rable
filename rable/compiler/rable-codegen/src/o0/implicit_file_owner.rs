//! Separate source-bound plan for the original acyclic one-byte File proof.
//! No caller bytes, runtime changes, file access or execution. The ordinary
//! byte-only plan cannot obtain this proof or any of these File-specific calls.
use super::implicit_byte_owner::{
    self as byte, Cell, Layout, Origin, Predicate, Runtime, Scratch, Step, Value,
};
use rable_logic::VerifiedFileBuffer;
use rable_mir::ownership::byte_buffer::{self as ir, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::FileExploration;
use std::collections::{BTreeSet, VecDeque};
type R<T> = Result<T, String>;
const HOST_ERROR: u64 = (-10i64) as u64;
const TAGGED_MIN: u64 = (1u64 << 63) | 1;
fn err(s: &str) -> String {
    format!("implicit File O0: {s}")
}
/// File tokens and byte-owner tokens occupy the same-width word but never
/// have interchangeable roles; the first has a high bit and nonzero serial.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Wire {
    PathOwner,
    FileToken,
    ByteOwner,
    OneByteRequest,
    Validity,
    TaggedTokenOrOpenError,
    CountOrHostError,
    CloseStatus,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum FileRuntime {
    PathValid,
    OpenReadonly,
    ReadInto,
    Close,
}
impl FileRuntime {
    pub(super) fn signature(self) -> (&'static str, &'static [Wire], Wire) {
        use Wire::*;
        match self {
            Self::PathValid => ("rable_file_path_valid", &[PathOwner], Validity),
            Self::OpenReadonly => (
                "rable_file_open_readonly",
                &[PathOwner],
                TaggedTokenOrOpenError,
            ),
            Self::ReadInto => (
                "rable_file_read_into",
                &[FileToken, ByteOwner, OneByteRequest],
                CountOrHostError,
            ),
            Self::Close => ("rable_file_close", &[FileToken], CloseStatus),
        }
    }
}
/// Only file-origin packets can contain this action type; pure byte packets
/// retain the exact already accepted byte micro-step enumeration unchanged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FileStep {
    Store(Cell, Value),
    Bool(Cell, Predicate),
    Guard(Predicate),
    Call(FileRuntime, Vec<Value>, Scratch),
    Choose {
        condition: Predicate,
        yes: Vec<FileStep>,
        no: Vec<FileStep>,
    },
    Goto(usize),
}
fn local(i: usize) -> Value {
    Value::Cell(Cell::Local(i))
}
fn n(v: u64) -> Value {
    Value::Literal(v)
}
fn value(v: Operand) -> Value {
    match v {
        Operand::Local(i) => local(i),
        Operand::U64(v) => n(v),
        Operand::U8(v) => n(v.into()),
        Operand::Bool(v) => n(v.into()),
    }
}
fn reply() -> Value {
    Value::Cell(Cell::Temp(Scratch::Reply))
}
fn eq(a: Value, b: Value) -> Predicate {
    Predicate::Eq(a, b)
}
fn le(a: Value, b: Value) -> Predicate {
    Predicate::UnsignedLe(a, b)
}
fn known(a: Value, values: &[u64]) -> Predicate {
    Predicate::OneOf(a, values.into())
}
fn store(i: usize, v: Value) -> FileStep {
    FileStep::Store(Cell::Local(i), v)
}
fn choose(condition: Predicate, yes: Vec<FileStep>, no: Vec<FileStep>) -> FileStep {
    FileStep::Choose { condition, yes, no }
}
fn call(runtime: FileRuntime, args: &[Value]) -> FileStep {
    FileStep::Call(runtime, args.into(), Scratch::Reply)
}
fn role(f: &BufferFunction, id: usize, ty: LocalType) -> R<()> {
    if f.locals.get(id) != Some(&ty) {
        return Err(err("exact source local role differs"));
    }
    Ok(())
}
fn hosted_op(f: &BufferFunction, op: &Op) -> R<Option<Vec<FileStep>>> {
    let r = reply();
    Ok(Some(match *op {
        Op::PathValid { path, dest } => {
            role(f, path, LocalType::Owner)?;
            role(f, dest, LocalType::Bool)?;
            let p = local(path);
            vec![choose(
                eq(p, n(0)),
                vec![store(dest, n(0))],
                vec![
                    FileStep::Guard(Predicate::PositiveSigned(p)),
                    call(FileRuntime::PathValid, &[p]),
                    FileStep::Guard(le(r, n(1))),
                    store(dest, r),
                ],
            )]
        }
        Op::FileReadInto {
            file,
            owner,
            requested,
            actual,
            status,
        } => {
            role(f, file, LocalType::File)?;
            role(f, owner, LocalType::Owner)?;
            role(f, actual, LocalType::U64)?;
            role(f, status, LocalType::U8)?;
            let (file, owner, req) = (local(file), local(owner), value(requested));
            // No second push: the original runtime alone publishes the byte
            // and advances its initialized prefix on a positive read result.
            vec![
                FileStep::Guard(le(n(TAGGED_MIN), file)),
                FileStep::Guard(Predicate::PositiveSigned(owner)),
                FileStep::Guard(eq(req, n(1))),
                call(FileRuntime::ReadInto, &[file, owner, req]),
                FileStep::Guard(known(r, &[0, 1, HOST_ERROR])),
                choose(
                    eq(r, n(HOST_ERROR)),
                    vec![store(actual, n(0)), store(status, n(2))],
                    vec![
                        store(actual, r),
                        choose(
                            eq(r, n(0)),
                            vec![store(status, n(1))],
                            vec![store(status, n(0))],
                        ),
                    ],
                ),
            ]
        }
        Op::FileClose { file, success } => {
            role(f, file, LocalType::File)?;
            role(f, success, LocalType::Bool)?;
            // Both ordinary results retire the one source capability, not
            // only successful close. Unknown statuses never become false.
            vec![
                FileStep::Guard(le(n(TAGGED_MIN), local(file))),
                call(FileRuntime::Close, &[local(file)]),
                FileStep::Guard(known(r, &[0, HOST_ERROR])),
                store(file, n(0)),
                FileStep::Bool(Cell::Local(success), eq(r, n(0))),
            ]
        }
        Op::ReadStdinByte { .. } | Op::WriteStdoutByte { .. } => {
            return Err(err("stdio forbidden in File proof"));
        }
        _ => return Ok(None),
    }))
}
fn hosted_exit(f: &BufferFunction, exit: &Exit) -> R<Option<Vec<FileStep>>> {
    let Exit::TryOpenReadonly {
        path,
        file,
        error,
        ok_block,
        err_block,
    } = *exit
    else {
        return Ok(None);
    };
    role(f, path, LocalType::Owner)?;
    role(f, file, LocalType::File)?;
    role(f, error, LocalType::U8)?;
    let r = reply();
    let p = local(path);
    // Path_valid is application UTF-8 policy, not a prerequisite for raw
    // open. Empty owner sentinel goes directly to source error3; a nonempty
    // buffer is validated by the fixed raw runtime without new path access.
    Ok(Some(vec![choose(
        eq(p, n(0)),
        vec![store(error, n(3)), FileStep::Goto(err_block)],
        vec![
            FileStep::Guard(Predicate::PositiveSigned(p)),
            call(FileRuntime::OpenReadonly, &[p]),
            choose(
                le(n(TAGGED_MIN), r),
                vec![store(file, r), FileStep::Goto(ok_block)],
                vec![
                    FileStep::Guard(known(r, &[1, 3])),
                    store(error, r),
                    FileStep::Goto(err_block),
                ],
            ),
        ],
    )]))
}
fn edges(e: &Exit) -> [Option<usize>; 2] {
    match *e {
        Exit::Goto(n) => [Some(n), None],
        Exit::Branch {
            then_block: a,
            else_block: b,
            ..
        }
        | Exit::TryIntoText {
            ok_block: a,
            err_block: b,
            ..
        }
        | Exit::TryOpenReadonly {
            ok_block: a,
            err_block: b,
            ..
        } => [Some(a), Some(b)],
        Exit::Return(_) => [None, None],
    }
}
fn order(f: &BufferFunction) -> R<Vec<usize>> {
    let mut incoming = vec![0usize; f.blocks.len()];
    for block in &f.blocks {
        for target in edges(&block.exit).into_iter().flatten() {
            *incoming
                .get_mut(target)
                .ok_or_else(|| err("stored edge outside graph"))? += 1;
        }
    }
    let mut ready: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(i, &n)| (n == 0).then_some(i))
        .collect();
    let mut seen = BTreeSet::from([f.entry]);
    let mut visited = 0;
    let mut out = vec![];
    while let Some(i) = ready.pop_front() {
        visited += 1;
        let live = seen.contains(&i);
        if live {
            out.push(i);
        }
        for target in edges(&f.blocks[i].exit).into_iter().flatten() {
            if live {
                seen.insert(target);
            }
            incoming[target] -= 1;
            if incoming[target] == 0 {
                ready.push_back(target);
            }
        }
    }
    if visited != f.blocks.len() || out.first() != Some(&f.entry) {
        return Err(err("cyclic/malformed original File graph"));
    }
    Ok(out)
}
#[derive(Debug, Eq, PartialEq)]
pub(super) enum PacketSteps {
    Byte(Vec<Step>),
    File(Vec<FileStep>),
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Packet<'p> {
    pub(super) origin: Origin<'p>,
    pub(super) steps: PacketSteps,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Payload<'p> {
    pub(super) layout: Layout,
    pub(super) file_local: usize,
    pub(super) order: Vec<usize>,
    pub(super) packets: Vec<Packet<'p>>,
    pub(super) buffer_imports: BTreeSet<Runtime>,
    pub(super) file_imports: BTreeSet<FileRuntime>,
}
fn scan(steps: &[FileStep], imports: &mut BTreeSet<FileRuntime>) -> R<()> {
    for step in steps {
        match step {
            FileStep::Call(runtime, args, out) => {
                if runtime.signature().1.len() != args.len() || *out != Scratch::Reply {
                    return Err(err("file call signature differs"));
                }
                imports.insert(*runtime);
            }
            FileStep::Choose { yes, no, .. } => {
                scan(yes, imports)?;
                scan(no, imports)?;
            }
            _ => {}
        }
    }
    Ok(())
}
fn payload(proof: &VerifiedFileBuffer) -> R<Payload<'_>> {
    let f = proof.function();
    if !f.params.is_empty()
        || f.blocks.len() > 256
        || f.locals.len() > 256
        || f.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > 4096
    {
        return Err(err("original File graph exceeds bound"));
    }
    ir::check_file(f).map_err(|why| format!("implicit File structural: {why:?}"))?;
    let file_local = f
        .locals
        .iter()
        .position(|t| *t == LocalType::File)
        .ok_or_else(|| err("exact File local absent"))?;
    // Complete stored graph is checked, not just reachable packets.
    for b in &f.blocks {
        for op in &b.ops {
            if hosted_op(f, op)?.is_none() {
                byte::op_steps(op)?;
            }
        }
        if hosted_exit(f, &b.exit)?.is_none() {
            byte::exit_steps(&b.exit)?;
        }
    }
    let order = order(f)?;
    let mut packets = vec![];
    let mut buffer_imports = BTreeSet::new();
    let mut file_imports = BTreeSet::new();
    for &block in &order {
        for (index, source) in f.blocks[block].ops.iter().enumerate() {
            let steps = if let Some(file) = hosted_op(f, source)? {
                scan(&file, &mut file_imports)?;
                PacketSteps::File(file)
            } else {
                let s = byte::op_steps(source)?;
                byte::scan(&s, &mut buffer_imports)?;
                PacketSteps::Byte(s)
            };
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
        let steps = if let Some(file) = hosted_exit(f, source)? {
            scan(&file, &mut file_imports)?;
            PacketSteps::File(file)
        } else {
            let s = byte::exit_steps(source)?;
            byte::scan(&s, &mut buffer_imports)?;
            PacketSteps::Byte(s)
        };
        packets.push(Packet {
            origin: Origin::Exit { block, source },
            steps,
        });
    }
    if buffer_imports.contains(&Runtime::ReadStdin)
        || buffer_imports.contains(&Runtime::WriteStdout)
        || !file_imports.contains(&FileRuntime::OpenReadonly)
    {
        return Err(err("unexpected runtime capability selection"));
    }
    Ok(Payload {
        layout: Layout::new(f),
        file_local,
        order,
        packets,
        buffer_imports,
        file_imports,
    })
}
pub(super) struct Plan<'p> {
    proof: &'p VerifiedFileBuffer,
    reference: FileExploration,
    payload: Payload<'p>,
}
impl<'p> Plan<'p> {
    pub(super) fn prepare(proof: &'p VerifiedFileBuffer) -> R<Self> {
        let payload = payload(proof)?;
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_file(proof.function(), 65_536)
                .map_err(|why| format!("implicit File reference: {why:?}"))?;
        proof
            .check_reference_observations(&reference)
            .map_err(|why| format!("implicit File reference mismatch: {why:?}"))?;
        Ok(Self {
            proof,
            reference,
            payload,
        })
    }
    pub(super) fn payload(&self) -> &Payload<'p> {
        &self.payload
    }
    pub(super) fn check(&self, proof: &VerifiedFileBuffer) -> R<()> {
        if !std::ptr::eq(proof, self.proof) || payload(proof)? != self.payload {
            return Err(err("detached original File proof/plan"));
        }
        proof
            .check_reference_observations(&self.reference)
            .map_err(|why| format!("implicit File reference mismatch: {why:?}"))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str = include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
    fn proof(source: &str) -> R<VerifiedFileBuffer> {
        let ast = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
        let (f, allowed) =
            rable_mir::byte_buffer::lower_source_file(&ast).map_err(|e| format!("{e:?}"))?;
        assert!(rable_logic::verify_byte_buffer_multi(&f, &allowed).is_err());
        rable_logic::verify_byte_buffer_file(&f, &allowed).map_err(|e| format!("{e:?}"))
    }
    #[test]
    fn original_one_byte_file_reference_exact_roles_and_detached_denial() {
        let p = proof(SOURCE).unwrap();
        let plan = Plan::prepare(&p).unwrap();
        plan.check(&p).unwrap();
        let separate = proof(SOURCE).unwrap();
        assert!(plan.check(&separate).is_err());
        let d = plan.payload();
        assert_eq!(d.layout.locals[d.file_local], LocalType::File);
        assert_eq!(
            d.file_imports,
            BTreeSet::from([
                FileRuntime::OpenReadonly,
                FileRuntime::PathValid,
                FileRuntime::ReadInto,
                FileRuntime::Close
            ])
        );
        assert!(d.buffer_imports.contains(&Runtime::Release));
        assert!(d.packets.iter().any(|packet| matches!(
            packet.origin,
            Origin::Exit {
                source: Exit::TryOpenReadonly { .. },
                ..
            }
        ) && matches!(packet.steps, PacketSteps::File(_))));
        assert_eq!(
            FileRuntime::ReadInto.signature().1,
            &[Wire::FileToken, Wire::ByteOwner, Wire::OneByteRequest]
        );
        assert_eq!(
            FileRuntime::OpenReadonly.signature().2,
            Wire::TaggedTokenOrOpenError
        );
        assert!(
            proof(&SOURCE.replace("&mut bytes, 1, &mut actual", "&mut bytes, 2, &mut actual"))
                .is_err()
        );
        assert!(proof(&SOURCE.replace(" || result == 1", "")).is_err());
    }
    #[test]
    fn original_application_path_predicate_is_distinct_from_raw_open() {
        let strict = SOURCE.replace("97", "255");
        let raw=strict.replace("let valid: bool = file_path_valid(&path);\n    let invalid: bool = valid == false;\n    if invalid { vec_drop(path); return 6; }", "");
        let raw=raw.replace("let valid: bool = file_path_valid(&path);\r\n    let invalid: bool = valid == false;\r\n    if invalid { vec_drop(path); return 6; }", "");
        let a = proof(&strict).unwrap();
        let b = proof(&raw).unwrap();
        assert!(
            Plan::prepare(&a)
                .unwrap()
                .payload()
                .file_imports
                .contains(&FileRuntime::PathValid)
        );
        let other = Plan::prepare(&b).unwrap();
        assert!(
            !other
                .payload()
                .file_imports
                .contains(&FileRuntime::PathValid)
        );
        assert!(
            other
                .payload()
                .file_imports
                .contains(&FileRuntime::OpenReadonly)
        );
    }
}

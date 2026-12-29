//! Distinct own x86-64 O0 caller for the original sealed one-byte File
//! controller. Reuses only the existing private byte-frame emitter mechanics.
//! File calls remain separate typed placeholders; no linker/runtime/host work.
use super::*;
use crate::o0::implicit_file_owner::{
    FileRuntime, FileStep, PacketSteps, Payload, Plan as FilePlan,
};
use crate::o0::implicit_microstep_catalog as byte_reloc;
use rable_logic::VerifiedFileBuffer;
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super::super) struct FileCall {
    pub(in super::super::super) site: Site,
    pub(in super::super::super) runtime: FileRuntime,
    pub(in super::super::super) args: Vec<Value>,
    pub(in super::super::super) out: Scratch,
    pub(in super::super::super) start: usize,
    pub(in super::super::super) opcode: usize,
    pub(in super::super::super) next: usize,
    pub(in super::super::super) end: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super::super) enum FileKind {
    Common(StepKind),
    Call(FileRuntime),
    Choose,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super::super) struct FileRange {
    pub(in super::super::super) site: Site,
    pub(in super::super::super) kind: FileKind,
    pub(in super::super::super) start: usize,
    pub(in super::super::super) end: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(in super::super::super) struct FileEmission {
    /// All original packet ranges and both byte-origin and file-origin text.
    /// `body.calls/steps` describe only byte-origin packets. File metadata
    /// is deliberately not relabeled as a buffer-runtime call.
    pub(in super::super::super) body: Emission,
    pub(in super::super::super) file_local: usize,
    pub(in super::super::super) file_calls: Vec<FileCall>,
    pub(in super::super::super) file_steps: Vec<FileRange>,
}
struct FileEmit<'a> {
    common: Emit<'a>,
    file_calls: Vec<FileCall>,
    file_steps: Vec<FileRange>,
}
impl FileEmit<'_> {
    fn primitive(&mut self, site: Site, step: Step) -> R<(FileKind, bool)> {
        let falls = self.common.step(site.clone(), &step)?;
        let range = self
            .common
            .steps
            .pop()
            .ok_or_else(|| err("File primitive metadata absent"))?;
        if range.site != site {
            return Err(err("File primitive source sidecar differs"));
        }
        Ok((FileKind::Common(range.kind), falls))
    }
    fn sequence(&mut self, packet: usize, parent: &[usize], steps: &[FileStep]) -> R<bool> {
        let mut falls = true;
        for (i, s) in steps.iter().enumerate() {
            if !falls {
                return Err(err("File microstep after terminal transfer"));
            }
            let mut path = parent.to_vec();
            path.push(i);
            falls = self.step(Site { packet, path }, s)?;
        }
        Ok(falls)
    }
    fn step(&mut self, site: Site, step: &FileStep) -> R<bool> {
        let start = self.common.code.position();
        let (kind, falls) = match step {
            FileStep::Store(cell, v) => self.primitive(site.clone(), Step::Store(*cell, *v))?,
            FileStep::Bool(cell, p) => {
                self.primitive(site.clone(), Step::Bool(*cell, p.clone()))?
            }
            FileStep::Guard(p) => self.primitive(site.clone(), Step::Guard(p.clone()))?,
            FileStep::Goto(block) => self.primitive(site.clone(), Step::Goto(*block))?,
            FileStep::Call(runtime, args, out) => {
                if args.len() != runtime.signature().1.len() || *out != Scratch::Reply {
                    return Err(err("File runtime ABI arity/scratch differs"));
                }
                for (i, &arg) in args.iter().enumerate() {
                    self.common.load_value(A, arg)?;
                    asm(self
                        .common
                        .code
                        .mov_reg(asm(Register::sysv_argument(i))?, A))?;
                }
                let opcode = self.common.code.position();
                asm(self.common.code.emit(&[0xe8, 0, 0, 0, 0]))?;
                let next = self.common.code.position();
                self.common.store(Cell::Temp(*out), A)?;
                self.file_calls.push(FileCall {
                    site: site.clone(),
                    runtime: *runtime,
                    args: args.clone(),
                    out: *out,
                    start,
                    opcode,
                    next,
                    end: self.common.code.position(),
                });
                (FileKind::Call(*runtime), true)
            }
            FileStep::Choose { condition, yes, no } => {
                let positive = asm(self.common.code.new_label())?;
                let negative = asm(self.common.code.new_label())?;
                self.common.branch_true(condition, positive)?;
                asm(self.common.code.jmp(negative))?;
                asm(self.common.code.bind(positive))?;
                let mut p = site.path.clone();
                p.push(0);
                let yes_falls = self.sequence(site.packet, &p, yes)?;
                let join = if yes_falls {
                    let j = asm(self.common.code.new_label())?;
                    asm(self.common.code.jmp(j))?;
                    Some(j)
                } else {
                    None
                };
                asm(self.common.code.bind(negative))?;
                let mut p = site.path.clone();
                p.push(1);
                let no_falls = self.sequence(site.packet, &p, no)?;
                if let Some(join) = join {
                    asm(self.common.code.bind(join))?;
                }
                (FileKind::Choose, yes_falls || no_falls)
            }
        };
        self.file_steps.push(FileRange {
            site,
            kind,
            start,
            end: self.common.code.position(),
        });
        Ok(falls)
    }
}
fn catalog(
    steps: &[FileStep],
    packet: usize,
    parent: &[usize],
    out: &mut BTreeSet<(usize, Vec<usize>)>,
) {
    for (i, s) in steps.iter().enumerate() {
        let mut path = parent.to_vec();
        path.push(i);
        match s {
            FileStep::Call(..) => {
                out.insert((packet, path));
            }
            FileStep::Choose { yes, no, .. } => {
                let mut p = path.clone();
                p.push(0);
                catalog(yes, packet, &p, out);
                path.push(1);
                catalog(no, packet, &path, out);
            }
            _ => {}
        }
    }
}
fn resolve<'a>(steps: &'a [FileStep], path: &[usize]) -> R<&'a FileStep> {
    let (&i, rest) = path
        .split_first()
        .ok_or_else(|| err("File source step missing"))?;
    let step = steps
        .get(i)
        .ok_or_else(|| err("File source step index differs"))?;
    if rest.is_empty() {
        return Ok(step);
    }
    let (&branch, tail) = rest
        .split_first()
        .ok_or_else(|| err("File source arm absent"))?;
    let FileStep::Choose { yes, no, .. } = step else {
        return Err(err("File source path through non-branch"));
    };
    resolve(
        match branch {
            0 => yes,
            1 => no,
            _ => return Err(err("File source branch id differs")),
        },
        tail,
    )
}
fn check_call_bytes(
    bytes: &[u8],
    layout: &Layout,
    start: usize,
    opcode: usize,
    next: usize,
    end: usize,
    out: Scratch,
) -> R<()> {
    let mut store = vec![0x48, 0x89, 0x85];
    store.extend(layout.displacement(Cell::Temp(out))?.to_le_bytes());
    if start > opcode
        || opcode.checked_add(5) != Some(next)
        || next.checked_add(7) != Some(end)
        || bytes.get(opcode..next) != Some(&[0xe8, 0, 0, 0, 0])
        || bytes.get(next..end) != Some(store.as_slice())
    {
        return Err(err("exact File/byte runtime E8/result capture differs"));
    }
    Ok(())
}
fn check_catalog(p: &Payload<'_>, e: &FileEmission) -> R<()> {
    let mut expected = BTreeSet::new();
    let mut byte_expected = BTreeSet::new();
    for (i, packet) in p.packets.iter().enumerate() {
        match &packet.steps {
            PacketSteps::File(steps) => catalog(steps, i, &[], &mut expected),
            PacketSteps::Byte(steps) => byte_reloc::call_sites(steps, i, &[], &mut byte_expected),
        }
    }
    let mut seen = BTreeSet::new();
    let mut byte_seen = BTreeSet::new();
    let mut offsets = BTreeSet::new();
    for c in &e.body.calls {
        let packet = p
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("byte call source packet absent"))?;
        let PacketSteps::Byte(steps) = &packet.steps else {
            return Err(err("byte call assigned File packet"));
        };
        let Step::Call { runtime, args, out } = byte_reloc::resolve(steps, &c.site.path)? else {
            return Err(err("byte call assigned noncall source step"));
        };
        if *runtime != c.runtime
            || args != &c.args
            || *out != c.out
            || !byte_seen.insert((c.site.packet, c.site.path.clone()))
            || !offsets.insert(c.opcode)
        {
            return Err(err("exact byte source call identity or duplicate differs"));
        }
        let range = e
            .body
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("byte call machine packet missing"))?;
        if c.start < range.start || c.end > range.end {
            return Err(err("byte call escapes source packet"));
        }
        check_call_bytes(
            &e.body.bytes,
            &p.layout,
            c.start,
            c.opcode,
            c.next,
            c.end,
            c.out,
        )?;
    }
    for c in &e.file_calls {
        let packet = p
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("File call source packet absent"))?;
        let PacketSteps::File(steps) = &packet.steps else {
            return Err(err("File call assigned byte-only packet"));
        };
        let FileStep::Call(runtime, args, out) = resolve(steps, &c.site.path)? else {
            return Err(err("File call assigned noncall source step"));
        };
        if *runtime != c.runtime
            || args != &c.args
            || *out != c.out
            || !seen.insert((c.site.packet, c.site.path.clone()))
            || !offsets.insert(c.opcode)
        {
            return Err(err("File exact source call role/offset differs"));
        }
        let range = e
            .body
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("File call machine packet missing"))?;
        if c.start < range.start || c.end > range.end {
            return Err(err("File call escapes source packet"));
        }
        check_call_bytes(
            &e.body.bytes,
            &p.layout,
            c.start,
            c.opcode,
            c.next,
            c.end,
            c.out,
        )?;
    }
    if seen != expected
        || byte_seen != byte_expected
        || e.file_calls
            .iter()
            .map(|c| c.runtime)
            .collect::<BTreeSet<_>>()
            != p.file_imports
        || e.body
            .calls
            .iter()
            .map(|c| c.runtime)
            .collect::<BTreeSet<_>>()
            != p.buffer_imports
    {
        return Err(err("exact File/byte source call catalog differs"));
    }
    Ok(())
}
/// Reprepare the sealed File proof internally. No detached or mutable plan,
/// synthetic runtime call, or raw path provided by the caller is accepted.
pub(in super::super::super) fn emit_file(proof: &VerifiedFileBuffer) -> R<FileEmission> {
    let plan = FilePlan::prepare(proof)?;
    plan.check(proof)?;
    let p = plan.payload();
    let frame = frame(&p.layout)?;
    if matches!(
        proof.function().return_type,
        Some(LocalType::File | LocalType::Owner)
    ) {
        return Err(err("noncopy File-controller result"));
    }
    let mut e = FileEmit {
        common: Emit {
            layout: &p.layout,
            frame,
            code: Assembler::new(),
            labels: BTreeMap::new(),
            blocks: BTreeMap::new(),
            packets: vec![],
            steps: vec![],
            calls: vec![],
        },
        file_calls: vec![],
        file_steps: vec![],
    };
    asm(e.common.code.prologue(frame))?;
    for &block in &p.order {
        e.common
            .labels
            .insert(block, asm(e.common.code.new_label())?);
    }
    let mut current = None;
    for (ordinal, packet) in p.packets.iter().enumerate() {
        let (block, statement) = match packet.origin {
            Origin::Op { block, index, .. } => (block, Some(index)),
            Origin::Exit { block, .. } => (block, None),
        };
        if current != Some(block) {
            if e.common.blocks.contains_key(&block) {
                return Err(err("repeated original File block"));
            }
            current = Some(block);
            asm(e.common.code.bind(e.common.labels[&block]))?;
            e.common.blocks.insert(block, e.common.code.position());
        }
        let start = e.common.code.position();
        let falls = match &packet.steps {
            PacketSteps::Byte(s) => e.common.sequence(ordinal, &[], s)?,
            PacketSteps::File(s) => e.sequence(ordinal, &[], s)?,
        };
        if falls != statement.is_some() {
            return Err(err("File source packet/terminal fallthrough differs"));
        }
        e.common.packets.push(PacketRange {
            packet: ordinal,
            block,
            statement,
            start,
            end: e.common.code.position(),
        });
    }
    if e.common.blocks.keys().copied().collect::<BTreeSet<_>>() != p.order.iter().copied().collect()
        || e.common.calls.len() + e.file_calls.len() > 4 * 4096 + 256
    {
        return Err(err("File source machine block/call budget differs"));
    }
    e.common
        .steps
        .sort_by(|a, b| (&a.site.packet, &a.site.path).cmp(&(&b.site.packet, &b.site.path)));
    e.file_steps
        .sort_by(|a, b| (&a.site.packet, &a.site.path).cmp(&(&b.site.packet, &b.site.path)));
    let body = Emission {
        bytes: asm(e.common.code.finish())?,
        frame_bytes: frame.frame_bytes(),
        local_words: p.layout.locals.len(),
        entry: proof.function().entry,
        return_kind: proof.function().return_type,
        blocks: e.common.blocks,
        packets: e.common.packets,
        steps: e.common.steps,
        calls: e.common.calls,
    };
    let output = FileEmission {
        body,
        file_local: p.file_local,
        file_calls: e.file_calls,
        file_steps: e.file_steps,
    };
    check_catalog(p, &output)?;
    Ok(output)
}
#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str =
        include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
    fn proof(source: &str) -> VerifiedFileBuffer {
        let (f, allowed) =
            rable_mir::byte_buffer::lower_source_file(&rable_syntax::parse(source).unwrap())
                .unwrap();
        rable_logic::verify_byte_buffer_file(&f, &allowed).unwrap()
    }
    #[test]
    fn exact_original_file_machine_body_roles_and_capture_no_link() {
        let p = proof(SOURCE);
        let plan = FilePlan::prepare(&p).unwrap();
        let e = emit_file(&p).unwrap();
        assert_eq!(e, emit_file(&p).unwrap());
        assert_eq!(e.file_local, plan.payload().file_local);
        assert_eq!(e.body.packets.len(), plan.payload().packets.len());
        assert_eq!(
            e.body.frame_bytes as usize,
            plan.payload().layout.frame_bytes
        );
        assert!(e.body.bytes.starts_with(&[0x55, 0x48, 0x89, 0xe5]));
        let read = e
            .file_calls
            .iter()
            .find(|c| c.runtime == FileRuntime::ReadInto)
            .unwrap();
        assert_eq!(read.args[0], Value::Cell(Cell::Local(e.file_local)));
        assert_eq!(read.args[2], Value::Literal(1));
        assert_eq!(
            e.file_calls
                .iter()
                .filter(|c| c.runtime == FileRuntime::OpenReadonly)
                .count(),
            1
        );
        for step in &e.file_steps {
            if let FileKind::Common(StepKind::Guard { trap }) = step.kind {
                assert_eq!(&e.body.bytes[trap..trap + 2], &[0x0f, 0x0b]);
            }
        }
        let mut wrong = emit_file(&p).unwrap();
        let c = wrong
            .file_calls
            .iter_mut()
            .find(|c| c.runtime == FileRuntime::ReadInto)
            .unwrap();
        c.args.swap(0, 1);
        assert!(check_catalog(plan.payload(), &wrong).is_err());
        let mut wrong = emit_file(&p).unwrap();
        let at = wrong.file_calls[0].next;
        wrong.body.bytes[at] ^= 1;
        assert!(check_catalog(plan.payload(), &wrong).is_err());
        let mut wrong = emit_file(&p).unwrap();
        wrong.file_calls[0].site.path[0] ^= 1;
        assert!(check_catalog(plan.payload(), &wrong).is_err());
    }
}

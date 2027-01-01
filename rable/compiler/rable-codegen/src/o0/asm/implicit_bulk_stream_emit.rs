//! Original proof-bound own O0 bulk-stream controller, one read and one
//! ranked backedge. The bulk call is a distinct wire site, never an old
//! byte/stdin runtime call. Data-only bytes and source sidecar; no link/host.
use super::*;
use crate::o0::{
    implicit_bulk_stream_loop::{
        Arithmetic, Arm, Edge, Origin as BulkOrigin, Payload, Plan as BulkPlan, ReadAbi, Steps,
    },
    implicit_microstep_catalog as byte_reloc,
};
use rable_logic::VerifiedBulkStreamLoop;
use rable_mir::{
    bulk_stream_loop::BulkVariant, ownership::byte_buffer::Exit, stream_loop::LoopCutpoint,
};
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super::super) struct ArithmeticRange {
    pub(in super::super::super) packet: usize,
    pub(in super::super::super) kind: Arithmetic,
    pub(in super::super::super) start: usize,
    pub(in super::super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super::super) struct ReadRange {
    pub(in super::super::super) packet: usize,
    pub(in super::super::super) abi: ReadAbi,
    pub(in super::super::super) start: usize,
    pub(in super::super::super) opcode: usize,
    pub(in super::super::super) next: usize,
    pub(in super::super::super) capture_end: usize,
    pub(in super::super::super) eof: usize,
    pub(in super::super::super) error: usize,
    pub(in super::super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super::super) struct EdgeRange {
    pub(in super::super::super) edge: Edge,
    pub(in super::super::super) opcode: usize,
    pub(in super::super::super) next: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(in super::super::super) struct BulkEmission {
    pub(in super::super::super) body: Emission,
    pub(in super::super::super) arithmetic: Vec<ArithmeticRange>,
    pub(in super::super::super) read: ReadRange,
    pub(in super::super::super) edges: Vec<EdgeRange>,
    pub(in super::super::super) rank: BulkVariant,
    pub(in super::super::super) cutpoint: LoopCutpoint,
}
fn local(id: usize) -> Value {
    Value::Cell(Cell::Local(id))
}
fn literal(value: u64) -> Value {
    Value::Literal(value)
}
fn guard(e: &mut Emit<'_>, condition: Condition) -> R<()> {
    let target = asm(e.code.new_label())?;
    asm(e.code.jcc(condition, target))?;
    asm(e.code.trap())?;
    asm(e.code.bind(target))
}
fn arithmetic(
    e: &mut Emit<'_>,
    packet: usize,
    kind: Arithmetic,
    dest: usize,
    left: Value,
    right: Value,
) -> R<ArithmeticRange> {
    let start = e.code.position();
    e.load_value(A, left)?;
    e.load_value(C, right)?;
    match kind {
        Arithmetic::UnsignedLt => {
            asm(e.code.cmp(A, C))?;
            asm(e.code.setcc(A, Condition::Below))?;
        }
        Arithmetic::CheckedSub => {
            asm(e.code.cmp(A, C))?;
            guard(e, Condition::AboveEq)?;
            asm(e.code.sub(A, C))?;
        }
        Arithmetic::CheckedAdd => {
            asm(e.code.add(A, C))?;
            guard(e, Condition::AboveEq)?;
        }
    }
    e.store(Cell::Local(dest), A)?;
    Ok(ArithmeticRange {
        packet,
        kind,
        start,
        end: e.code.position(),
    })
}
fn terminal_values(e: &mut Emit<'_>, abi: ReadAbi, status: u64) -> R<()> {
    asm(e.code.mov_imm(A, 0))?;
    e.store(Cell::Local(abi.actual), A)?;
    asm(e.code.mov_imm(A, status))?;
    e.store(Cell::Local(abi.status), A)
}
fn read(e: &mut Emit<'_>, packet: usize, abi: ReadAbi) -> R<ReadRange> {
    let start = e.code.position();
    let request = local(abi.requested);
    let raw = Value::Cell(Cell::Temp(Scratch::Reply));
    // Original runtime takes the live owner handle and exact remaining count.
    // This guard/ABI is distinct from scalar stdin and never publishes bytes
    // or grows the owner itself. The runtime alone initializes the suffix.
    e.cmp(local(abi.owner), literal(0))?;
    guard(e, Condition::Greater)?;
    e.cmp(request, literal(0))?;
    guard(e, Condition::Ne)?;
    e.cmp(request, literal(abi.limit))?;
    guard(e, Condition::BelowEq)?;
    for (i, arg) in [local(abi.owner), request].into_iter().enumerate() {
        e.load_value(A, arg)?;
        asm(e.code.mov_reg(asm(Register::sysv_argument(i))?, A))?;
    }
    let opcode = e.code.position();
    asm(e.code.emit(&[0xe8, 0, 0, 0, 0]))?;
    let next = e.code.position();
    e.store(Cell::Temp(Scratch::Reply), A)?;
    let capture_end = e.code.position();
    let eof_label = asm(e.code.new_label())?;
    let error_label = asm(e.code.new_label())?;
    let join = asm(e.code.new_label())?;
    e.cmp(raw, literal(0))?;
    asm(e.code.jcc(Condition::Eq, eof_label))?;
    e.cmp(raw, literal((-10i64) as u64))?;
    asm(e.code.jcc(Condition::Eq, error_label))?;
    e.cmp(raw, literal(0))?;
    guard(e, Condition::Greater)?;
    e.cmp(raw, request)?;
    guard(e, Condition::BelowEq)?;
    // No narrowing: validated full count is retained as the exact source
    // actual; both result slots are written on every ordinary reply.
    e.load_value(A, raw)?;
    e.store(Cell::Local(abi.actual), A)?;
    asm(e.code.mov_imm(A, 0))?;
    e.store(Cell::Local(abi.status), A)?;
    asm(e.code.jmp(join))?;
    asm(e.code.bind(eof_label))?;
    let eof = e.code.position();
    terminal_values(e, abi, 1)?;
    asm(e.code.jmp(join))?;
    asm(e.code.bind(error_label))?;
    let error = e.code.position();
    terminal_values(e, abi, 2)?;
    asm(e.code.bind(join))?;
    Ok(ReadRange {
        packet,
        abi,
        start,
        opcode,
        next,
        capture_end,
        eof,
        error,
        end: e.code.position(),
    })
}
// Check the emitted actual instruction bytes independently of the encoder.
// This little exact cursor understands only original fixed scalar/read
// ranges, not arbitrary machine code or runtime behaviour.
struct Check<'a> {
    bytes: &'a [u8],
    layout: &'a Layout,
    pos: usize,
}
impl Check<'_> {
    fn expect(&mut self, expected: &[u8]) -> R<()> {
        let end = self
            .pos
            .checked_add(expected.len())
            .ok_or_else(|| err("bulk exact range overflow"))?;
        if self.bytes.get(self.pos..end) != Some(expected) {
            return Err(err("bulk actual fixed instruction bytes differ"));
        }
        self.pos = end;
        Ok(())
    }
    fn value(&mut self, reg: u8, v: Value) -> R<()> {
        match v {
            Value::Literal(n) => {
                self.expect(&[0x48, 0xb8 + reg])?;
                self.expect(&n.to_le_bytes())
            }
            Value::Cell(cell) => {
                self.expect(&[0x48, 0x8b, 0x85 | (reg << 3)])?;
                self.expect(&self.layout.displacement(cell)?.to_le_bytes())
            }
        }
    }
    fn store(&mut self, cell: Cell) -> R<()> {
        self.expect(&[0x48, 0x89, 0x85])?;
        self.expect(&self.layout.displacement(cell)?.to_le_bytes())
    }
    fn cmp(&mut self, left: Value, right: Value) -> R<()> {
        self.value(0, left)?;
        self.value(1, right)?;
        self.expect(&[0x48, 0x39, 0xc8])
    }
    fn trap_guard(&mut self, cc: u8) -> R<()> {
        self.expect(&[0x0f, cc, 2, 0, 0, 0, 0x0f, 0x0b])
    }
    fn branch(&mut self, op: &[u8], target: usize) -> R<()> {
        self.expect(op)?;
        let next = self
            .pos
            .checked_add(4)
            .ok_or_else(|| err("bulk branch overrun"))?;
        let disp =
            i32::try_from(target as i64 - next as i64).map_err(|_| err("bulk branch extent"))?;
        self.expect(&disp.to_le_bytes())
    }
    fn at(&self, offset: usize) -> R<()> {
        if self.pos != offset {
            return Err(err("bulk source sidecar actual range differs"));
        }
        Ok(())
    }
}
fn check_arithmetic(p: &Payload<'_>, b: &Emission, r: ArithmeticRange) -> R<()> {
    let packet = p
        .packets
        .get(r.packet)
        .ok_or_else(|| err("bulk arithmetic source packet"))?;
    let Steps::Arithmetic {
        kind,
        dest,
        left,
        right,
    } = packet.steps
    else {
        return Err(err("bulk arithmetic assigned nonarithmetic source"));
    };
    let range = b
        .packets
        .get(r.packet)
        .ok_or_else(|| err("bulk arithmetic machine packet"))?;
    if r.kind != kind || (range.start, range.end) != (r.start, r.end) {
        return Err(err("bulk arithmetic original range differs"));
    }
    let mut c = Check {
        bytes: &b.bytes,
        layout: &p.layout,
        pos: r.start,
    };
    c.value(0, left)?;
    c.value(1, right)?;
    match kind {
        Arithmetic::UnsignedLt => {
            c.expect(&[0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0])?
        }
        Arithmetic::CheckedSub => {
            c.expect(&[0x48, 0x39, 0xc8])?;
            c.trap_guard(0x83)?;
            c.expect(&[0x48, 0x29, 0xc8])?;
        }
        Arithmetic::CheckedAdd => {
            c.expect(&[0x48, 0x01, 0xc8])?;
            c.trap_guard(0x83)?;
        }
    }
    c.store(Cell::Local(dest))?;
    c.at(r.end)
}
fn check_read(p: &Payload<'_>, b: &Emission, r: ReadRange) -> R<()> {
    let packet = p
        .packets
        .get(r.packet)
        .ok_or_else(|| err("bulk read original packet"))?;
    let Steps::Read(abi) = packet.steps else {
        return Err(err("bulk read assigned wrong original packet"));
    };
    let BulkOrigin::Op { block, index, .. } = packet.origin else {
        return Err(err("bulk read assigned original exit"));
    };
    let range = b
        .packets
        .get(r.packet)
        .ok_or_else(|| err("bulk read actual packet"))?;
    if (block, index) != p.read_site
        || abi != p.read_abi
        || r.abi != abi
        || (range.start, range.end) != (r.start, r.end)
    {
        return Err(err("bulk read source identity/ABI differs"));
    }
    let mut c = Check {
        bytes: &b.bytes,
        layout: &p.layout,
        pos: r.start,
    };
    let raw = Value::Cell(Cell::Temp(Scratch::Reply));
    let request = local(abi.requested);
    c.cmp(local(abi.owner), literal(0))?;
    c.trap_guard(0x8f)?;
    c.cmp(request, literal(0))?;
    c.trap_guard(0x85)?;
    c.cmp(request, literal(abi.limit))?;
    c.trap_guard(0x86)?;
    c.value(0, local(abi.owner))?;
    c.expect(&[0x48, 0x89, 0xc7])?;
    c.value(0, request)?;
    c.expect(&[0x48, 0x89, 0xc6])?;
    c.at(r.opcode)?;
    c.expect(&[0xe8, 0, 0, 0, 0])?;
    c.at(r.next)?;
    c.store(Cell::Temp(Scratch::Reply))?;
    c.at(r.capture_end)?;
    c.cmp(raw, literal(0))?;
    c.branch(&[0x0f, 0x84], r.eof)?;
    c.cmp(raw, literal((-10i64) as u64))?;
    c.branch(&[0x0f, 0x84], r.error)?;
    c.cmp(raw, literal(0))?;
    c.trap_guard(0x8f)?;
    c.cmp(raw, request)?;
    c.trap_guard(0x86)?;
    c.value(0, raw)?;
    c.store(Cell::Local(abi.actual))?;
    c.value(0, literal(0))?;
    c.store(Cell::Local(abi.status))?;
    c.branch(&[0xe9], r.end)?;
    c.at(r.eof)?;
    c.value(0, literal(0))?;
    c.store(Cell::Local(abi.actual))?;
    c.value(0, literal(1))?;
    c.store(Cell::Local(abi.status))?;
    c.branch(&[0xe9], r.end)?;
    c.at(r.error)?;
    c.value(0, literal(0))?;
    c.store(Cell::Local(abi.actual))?;
    c.value(0, literal(2))?;
    c.store(Cell::Local(abi.status))?;
    c.at(r.end)
}
fn check_edges(p: &Payload<'_>, body: &Emission) -> R<Vec<EdgeRange>> {
    let mut edges = vec![];
    for r in &body.steps {
        let StepKind::Goto { block: target } = r.kind else {
            continue;
        };
        let packet = p
            .packets
            .get(r.site.packet)
            .ok_or_else(|| err("bulk original edge packet"))?;
        let BulkOrigin::Exit { block, source } = packet.origin else {
            return Err(err("bulk edge is not source exit"));
        };
        let arm = match *source {
            Exit::Goto(to) if to == target && r.site.path == [0] => Arm::Goto,
            Exit::Branch { else_block, .. } if else_block == target && r.site.path == [1, 0, 0] => {
                Arm::False
            }
            Exit::Branch { then_block, .. } if then_block == target && r.site.path == [1, 1, 0] => {
                Arm::True
            }
            _ => return Err(err("bulk original branch source differs")),
        };
        let wanted = *body
            .blocks
            .get(&target)
            .ok_or_else(|| err("bulk original target absent"))?;
        let mut c = Check {
            bytes: &body.bytes,
            layout: &p.layout,
            pos: r.start,
        };
        c.branch(&[0xe9], wanted)?;
        c.at(r.end)?;
        edges.push(EdgeRange {
            edge: Edge {
                from: block,
                to: target,
                arm,
            },
            opcode: r.start,
            next: r.end,
        });
    }
    if edges.len() != p.edges.len()
        || edges.iter().map(|r| r.edge).collect::<BTreeSet<_>>() != p.edges
    {
        return Err(err("bulk original edge inventory differs"));
    }
    let back: Vec<_> = edges.iter().filter(|r| r.edge.to <= r.edge.from).collect();
    if back.len() != 1
        || back[0].edge.from != p.cutpoint.latch
        || back[0].edge.to != p.cutpoint.header
        || body.blocks[&p.cutpoint.header] >= back[0].opcode
    {
        return Err(err("bulk original ranked backward branch differs"));
    }
    edges.sort_by_key(|r| r.opcode);
    Ok(edges)
}
fn check_calls(p: &Payload<'_>, b: &Emission, read: ReadRange) -> R<()> {
    let mut expected = BTreeSet::new();
    for (i, p) in p.packets.iter().enumerate() {
        if let Steps::Byte(steps) = &p.steps {
            byte_reloc::call_sites(steps, i, &[], &mut expected);
        }
    }
    let mut seen = BTreeSet::new();
    let mut offsets = BTreeSet::from([read.opcode]);
    for c in &b.calls {
        let packet = p
            .packets
            .get(c.site.packet)
            .ok_or_else(|| err("bulk original ordinary call packet"))?;
        let Steps::Byte(steps) = &packet.steps else {
            return Err(err("bulk ordinary runtime assigned nonbyte packet"));
        };
        let Step::Call { runtime, args, out } = byte_reloc::resolve(steps, &c.site.path)? else {
            return Err(err("bulk ordinary runtime assigned noncall source"));
        };
        if (*runtime, args, *out) != (c.runtime, &c.args, c.out)
            || !seen.insert((c.site.packet, c.site.path.clone()))
            || !offsets.insert(c.opcode)
        {
            return Err(err("bulk exact ordinary runtime/source role"));
        }
        let range = &b.packets[c.site.packet];
        if c.start < range.start
            || c.end > range.end
            || c.start > c.opcode
            || c.opcode.checked_add(5) != Some(c.next)
            || c.next.checked_add(7) != Some(c.end)
            || b.steps
                .iter()
                .filter(|r| {
                    r.site == c.site
                        && r.kind == StepKind::Call(*runtime)
                        && r.start == c.start
                        && r.end == c.end
                })
                .count()
                != 1
        {
            return Err(err("bulk ordinary call actual range differs"));
        }
        let mut check = Check {
            bytes: &b.bytes,
            layout: &p.layout,
            pos: c.opcode,
        };
        check.expect(&[0xe8, 0, 0, 0, 0])?;
        check.at(c.next)?;
        check.store(Cell::Temp(c.out))?;
        check.at(c.end)?;
    }
    if seen != expected
        || b.calls.iter().map(|c| c.runtime).collect::<BTreeSet<_>>() != p.ordinary_imports
    {
        return Err(err("bulk exact ordinary runtime catalog differs"));
    }
    // No push, read, scalar stdio, append, or new acquisition in read/latch.
    if b.calls.iter().any(|c| {
        b.packets[c.site.packet].block != 0 && matches!(c.runtime, Runtime::New | Runtime::Grow)
    }) {
        return Err(err("bulk allocation outside original pre-reserve"));
    }
    Ok(())
}
fn check(p: &Payload<'_>, e: &BulkEmission) -> R<()> {
    if e.rank != p.rank
        || e.cutpoint != p.cutpoint
        || e.body.packets.len() != p.packets.len()
        || e.body.blocks.len() != p.original.blocks.len()
        || e.body.return_kind != Some(LocalType::U64)
        || e.body.frame_bytes != 96
        || e.body.local_words != 9
        || e.body.entry != 0
    {
        return Err(err("bulk exact original frame/rank"));
    }
    let want: BTreeSet<_> = p
        .packets
        .iter()
        .enumerate()
        .filter_map(|(i, p)| matches!(p.steps, Steps::Arithmetic { .. }).then_some(i))
        .collect();
    let found: BTreeSet<_> = e.arithmetic.iter().map(|r| r.packet).collect();
    if e.arithmetic.len() != want.len() || found != want {
        return Err(err("bulk arithmetic source inventory differs"));
    }
    for &range in &e.arithmetic {
        check_arithmetic(p, &e.body, range)?;
    }
    check_read(p, &e.body, e.read)?;
    check_calls(p, &e.body, e.read)?;
    if check_edges(p, &e.body)? != e.edges {
        return Err(err("bulk exact actual edge sidecar differs"));
    }
    Ok(())
}
pub(in super::super::super) fn emit_bulk(proof: &VerifiedBulkStreamLoop) -> R<BulkEmission> {
    let plan = BulkPlan::prepare(proof)?;
    plan.check(proof)?;
    let p = plan.payload();
    let frame = frame(&p.layout)?;
    let mut e = Emit {
        layout: &p.layout,
        frame,
        code: Assembler::new(),
        labels: BTreeMap::new(),
        blocks: BTreeMap::new(),
        packets: vec![],
        steps: vec![],
        calls: vec![],
    };
    asm(e.code.prologue(frame))?;
    for block in 0..p.original.blocks.len() {
        e.labels.insert(block, asm(e.code.new_label())?);
    }
    let mut current = None;
    let mut arithmetic_ranges = vec![];
    let mut bulk_read = None;
    for (i, packet) in p.packets.iter().enumerate() {
        let (block, statement) = match packet.origin {
            BulkOrigin::Op { block, index, .. } => (block, Some(index)),
            BulkOrigin::Exit { block, .. } => (block, None),
        };
        if current != Some(block) {
            if e.blocks.contains_key(&block) {
                return Err(err("duplicate original bulk block"));
            }
            current = Some(block);
            asm(e.code.bind(e.labels[&block]))?;
            e.blocks.insert(block, e.code.position());
        }
        let start = e.code.position();
        let falls = match &packet.steps {
            Steps::Byte(steps) => e.sequence(i, &[], steps)?,
            Steps::Arithmetic {
                kind,
                dest,
                left,
                right,
            } => {
                arithmetic_ranges.push(arithmetic(&mut e, i, *kind, *dest, *left, *right)?);
                true
            }
            Steps::Read(abi) => {
                if bulk_read.replace(read(&mut e, i, *abi)?).is_some() {
                    return Err(err("more than one original bulk read"));
                }
                true
            }
        };
        if falls != statement.is_some() {
            return Err(err("bulk original packet/terminal fallthrough differs"));
        }
        e.packets.push(PacketRange {
            packet: i,
            block,
            statement,
            start,
            end: e.code.position(),
        });
    }
    e.steps
        .sort_by(|a, b| (&a.site.packet, &a.site.path).cmp(&(&b.site.packet, &b.site.path)));
    let body = Emission {
        bytes: asm(e.code.finish())?,
        frame_bytes: frame.frame_bytes(),
        local_words: p.layout.locals.len(),
        entry: 0,
        return_kind: Some(LocalType::U64),
        blocks: e.blocks,
        packets: e.packets,
        steps: e.steps,
        calls: e.calls,
    };
    let edges = check_edges(p, &body)?;
    let out = BulkEmission {
        body,
        arithmetic: arithmetic_ranges,
        read: bulk_read.ok_or_else(|| err("original bulk read absent"))?,
        edges,
        rank: p.rank,
        cutpoint: p.cutpoint,
    };
    check(p, &out)?;
    Ok(out)
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::bulk_stream_loop::BulkStreamPlan;
    #[test]
    fn original_bulk_single_actual_read_and_guarded_ranked_backedge_no_link() {
        let mut sizes = vec![];
        for n in [0, 1, 17, 4096] {
            let proof =
                rable_logic::verify_bounded_bulk_stream(&BulkStreamPlan::canonical(n).unwrap())
                    .unwrap();
            let plan = BulkPlan::prepare(&proof).unwrap();
            let e = emit_bulk(&proof).unwrap();
            assert_eq!(e, emit_bulk(&proof).unwrap());
            assert_eq!(e.rank.limit, n);
            assert_eq!(e.body.blocks.len(), 8);
            assert_eq!(e.arithmetic.len(), 3);
            assert_eq!(
                (
                    e.body.packets[e.read.packet].block,
                    e.body.packets[e.read.packet].statement
                ),
                (3, Some(1))
            );
            let back = e
                .edges
                .iter()
                .find(|r| r.edge.from == 5 && r.edge.to == 2)
                .unwrap();
            assert!(back.opcode > e.body.blocks[&2]);
            sizes.push(e.body.bytes.len());
            let mut wrong = emit_bulk(&proof).unwrap();
            wrong.body.bytes[back.opcode + 1] ^= 1;
            assert!(check(plan.payload(), &wrong).is_err());
            let mut wrong = emit_bulk(&proof).unwrap();
            wrong.body.bytes[e.read.next + 3] ^= 8;
            assert!(check(plan.payload(), &wrong).is_err());
            let mut wrong = emit_bulk(&proof).unwrap();
            wrong.read.eof = e.read.error;
            assert!(check(plan.payload(), &wrong).is_err());
            let mut wrong = emit_bulk(&proof).unwrap();
            wrong.body.bytes[e.read.error + 2] ^= 1;
            assert!(check(plan.payload(), &wrong).is_err());
            let mut wrong = emit_bulk(&proof).unwrap();
            let add = wrong
                .arithmetic
                .iter()
                .find(|r| r.kind == Arithmetic::CheckedAdd)
                .unwrap();
            let trap = (add.start..add.end - 1)
                .find(|&at| wrong.body.bytes.get(at..at + 2) == Some(&[0x0f, 0x0b]))
                .unwrap();
            wrong.body.bytes[trap] ^= 1;
            assert!(check(plan.payload(), &wrong).is_err());
        }
        assert!(sizes.iter().all(|n| *n == sizes[0]));
    }
}

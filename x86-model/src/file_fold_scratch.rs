//! Opt-in observation of private FileFold scratch. Only actual decoded memory
//! operations may initialize the snapshot and state; equal-value rewrites
//! remain observable. No machine address supplied by the source program.
use super::{Cpu, err};
use std::cell::{Cell, RefCell};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Direction {
    Read,
    Write,
}
#[derive(Clone, Copy, Debug)]
pub(super) struct Access {
    pub offset: usize,
    pub direction: Direction,
    pub bytes: [u8; 8],
    pub width: usize,
}

pub(super) struct Window {
    pub base: u64,
    pub size: usize,
    // None outside Cpu::step, so a separate observer reading registers or
    // stack never manufactures a read event.
    ops: RefCell<Option<Vec<Access>>>,
    pub probe: Cell<Option<(u64, u64, u8, bool)>>,
    pub protected: Cell<Option<(u64, u64)>>,
}
impl Window {
    pub fn new(base: u64, size: usize) -> Result<Self, String> {
        Self::checked(base, size, 4224)
    }
    pub(super) fn new_report(base: u64, size: usize) -> Result<Self, String> {
        Self::checked(base, size, 4248)
    }
    fn checked(base: u64, size: usize, maximum: usize) -> Result<Self, String> {
        if size == 0 || size > maximum || !base.is_multiple_of(8) {
            return err("invalid file fold scratch");
        }
        Cpu::stack_range(base, 1)?;
        Cpu::stack_range(
            base.checked_add(size as u64 - 1)
                .ok_or("fold slot extent")?,
            1,
        )?;
        Ok(Self {
            base,
            size,
            ops: RefCell::new(None),
            probe: Cell::new(None),
            protected: Cell::new(None),
        })
    }
    pub fn begin(&self) {
        self.ops.replace(Some(Vec::new()));
    }
    pub fn take(&self) -> Vec<Access> {
        self.ops.take().unwrap_or_default()
    }
    fn overlaps(&self, addr: u64, n: usize) -> Result<bool, String> {
        let end = addr
            .checked_add(n as u64)
            .ok_or("file fold access overflow")?;
        Ok(n != 0 && addr < self.base + self.size as u64 && self.base < end)
    }
    pub fn syscall_scratch(&self, addr: u64, n: usize) -> Result<(), String> {
        if self.overlaps(addr, n)? {
            return err("file syscall aliases private fold slot");
        }
        Ok(())
    }
    pub fn mapped(&self, addr: u64, data: &[u8], write: bool) -> Result<(), String> {
        if self.ops.borrow().is_none() {
            return Ok(());
        }
        if let Some((base, target, byte, seen)) = self.probe.get()
            && (super::byte_memory::ARENA_START..super::byte_memory::ARENA_END).contains(&addr)
        {
            if addr != target || target < base || data != [byte] || seen || write {
                return err("file fold READ touched wrong mapped byte");
            }
            self.probe.set(Some((base, target, byte, true)));
        } else if let Some((base, len)) = self.protected.get()
            && addr < base + len
            && addr
                .checked_add(data.len() as u64)
                .is_none_or(|end| end > base)
        {
            return err("fold main backing accessed outside checked snapshot read");
        }
        Ok(())
    }
    pub fn note(
        &self,
        addr: u64,
        w: usize,
        direction: Direction,
        value: u64,
    ) -> Result<(), String> {
        if !self.overlaps(addr, w)? {
            return Ok(());
        }
        let mut ops = self.ops.borrow_mut();
        let Some(ops) = ops.as_mut() else {
            return Ok(());
        };
        let offset = addr
            .checked_sub(self.base)
            .ok_or("access crosses fold scratch start")? as usize;
        if w > 8 || offset + w > self.size || ops.len() >= 8 {
            return err("file fold access exceeds slot or instruction budget");
        }
        ops.push(Access {
            offset,
            direction,
            bytes: value.to_le_bytes(),
            width: w,
        });
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Phase {
    Acquisition,
    Init,
    Between,
    Step,
    Finish,
    Done,
}

pub(super) struct Scratch {
    n: usize,
    logical: usize,
    w: usize,
    pub snapshot: Vec<u8>,
    pub read: usize,
    pub checked: Option<u8>,
    pub phase: Phase,
    pub last: Vec<u64>,
    fields: Vec<u8>,
    wrote: Vec<bool>,
    proposal: Vec<u8>,
    proposed: Vec<bool>,
    copied: Vec<bool>,
    fetched: Vec<bool>,
}
impl Scratch {
    pub fn new(n: usize, w: usize) -> Result<Self, String> {
        if n > 4096 || !(1..=8).contains(&w) {
            return err("invalid bounded file fold geometry");
        }
        Ok(Self {
            n,
            logical: n.next_multiple_of(8),
            w: w * 8,
            snapshot: vec![],
            read: 0,
            checked: None,
            phase: Phase::Acquisition,
            last: vec![],
            fields: vec![0; w * 8],
            wrote: vec![false; w * 8],
            proposal: vec![0; w * 8],
            proposed: vec![false; w * 8],
            copied: vec![false; w * 8],
            fetched: vec![false; w * 8],
        })
    }
    pub fn slot_len(&self) -> usize {
        self.logical + self.w * 2
    }
    pub fn committed_offset(&self) -> usize {
        self.logical
    }
    pub fn proposal_offset(&self) -> usize {
        self.logical + self.w
    }
    pub fn consume(&mut self, a: Access, main: bool) -> Result<(), String> {
        let end = a.offset.checked_add(a.width).ok_or("file fold extent")?;
        if a.width == 0 || a.width > 8 || end > self.slot_len() {
            return err("invalid scratch event");
        }
        if a.offset < self.logical {
            if end > self.n || !main {
                return err("non-main or padding access to file fold snapshot");
            }
            match (self.phase, a.direction) {
                (Phase::Acquisition, Direction::Write)
                    if a.width == 1
                        && a.offset == self.snapshot.len()
                        && self.checked == Some(a.bytes[0]) =>
                {
                    self.checked = None;
                    self.snapshot.push(a.bytes[0]);
                }
                (Phase::Between, Direction::Read)
                    if a.offset == self.read
                        && self.snapshot.get(a.offset..end) == Some(&a.bytes[..a.width]) =>
                {
                    self.read = end
                }
                _ => return err("file fold snapshot access outside exact copy or packing order"),
            }
            return Ok(());
        }
        let proposal = a.offset >= self.proposal_offset();
        let offset = a.offset
            - if proposal {
                self.proposal_offset()
            } else {
                self.committed_offset()
            };
        if offset + a.width > self.w {
            return err("file fold access crosses state slots");
        }
        let r = offset..offset + a.width;
        let bytes = &a.bytes[..a.width];
        match (proposal, self.phase, a.direction, main) {
            (false, Phase::Init, Direction::Write, false)
                if self.wrote[r.clone()].iter().all(|v| !*v) =>
            {
                self.fields[r.clone()].copy_from_slice(bytes);
                self.wrote[r].fill(true);
            }
            (true, Phase::Step, Direction::Write, false)
                if self.proposed[r.clone()].iter().all(|v| !*v) =>
            {
                self.proposal[r.clone()].copy_from_slice(bytes);
                self.proposed[r].fill(true);
            }
            (true, Phase::Between, Direction::Read, true)
                if self.proposed[r.clone()].iter().all(|v| *v)
                    && self.proposal[r.clone()] == *bytes
                    && self.fetched[r.clone()].iter().all(|v| !*v) =>
            {
                self.fetched[r].fill(true);
            }
            (false, Phase::Between, Direction::Write, true)
                if self.proposed[r.clone()].iter().all(|v| *v)
                    && self.proposal[r.clone()] == *bytes
                    && self.fetched[r.clone()].iter().all(|v| *v)
                    && self.copied[r.clone()].iter().all(|v| !*v) =>
            {
                self.fields[r.clone()].copy_from_slice(bytes);
                self.copied[r].fill(true);
            }
            (false, Phase::Between, Direction::Read, true)
                if self.wrote[r.clone()].iter().all(|v| *v) && self.fields[r] == *bytes => {}
            _ => return err("file fold state slot access out of phase or value differs"),
        }
        Ok(())
    }
    // Distinct report-only read after the old scalar finish. No old profile
    // calls this method; no snapshot/proposal reads or stores are admitted.
    pub(super) fn report_state_load(&self, a: Access, main: bool) -> Result<(), String> {
        let offset = a
            .offset
            .checked_sub(self.committed_offset())
            .ok_or("report loaded outside committed state")?;
        let end = offset
            .checked_add(a.width)
            .ok_or("report state load overflow")?;
        if self.phase != Phase::Done
            || !main
            || a.direction != Direction::Read
            || a.width == 0
            || a.width > 8
            || end > self.w
            || !self.wrote[offset..end].iter().all(|v| *v)
            || self.fields[offset..end] != a.bytes[..a.width]
        {
            return err("report read must be actual exact committed state");
        }
        Ok(())
    }
    pub fn result(&mut self, init: bool) -> Result<Vec<u64>, String> {
        let (bytes, written) = if init {
            (&self.fields, &self.wrote)
        } else {
            (&self.proposal, &self.proposed)
        };
        if !written.iter().all(|v| *v) {
            return err("file fold did not initialize every state byte");
        }
        let (words, tail) = bytes.as_chunks::<8>();
        if !tail.is_empty() {
            return err("file fold state slot has partial words");
        }
        let result = words
            .iter()
            .copied()
            .map(u64::from_le_bytes)
            .collect::<Vec<_>>();
        self.last = result.clone();
        self.phase = Phase::Between;
        if !init {
            self.copied.fill(false);
        }
        Ok(result)
    }
    pub fn prepare(&mut self) -> Result<(), String> {
        if self.proposed.iter().any(|v| *v) && !self.copied.iter().all(|v| *v) {
            return err("file fold did not commit full proposed state");
        }
        self.proposed.fill(false);
        self.fetched.fill(false);
        self.copied.fill(false);
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn event(offset: usize, direction: Direction, data: &[u8]) -> Access {
        let mut bytes = [0; 8];
        bytes[..data.len()].copy_from_slice(data);
        Access {
            offset,
            direction,
            bytes,
            width: data.len(),
        }
    }
    #[test]
    fn snapshot_is_single_read_then_single_store_and_rejects_padding() {
        let mut s = Scratch::new(17, 2).unwrap();
        let write = |i, b| event(i, Direction::Write, &[b]);
        assert!(s.consume(write(0, 0), true).is_err());
        for i in 0..17 {
            s.checked = Some(i as u8);
            assert!(s.consume(write(i, i as u8), false).is_err());
            assert!(s.consume(write(i, i as u8 + 1), true).is_err());
            s.consume(write(i, i as u8), true).unwrap();
            assert!(s.consume(write(i, i as u8), true).is_err());
        }
        s.checked = Some(0);
        assert!(s.consume(write(17, 0), true).is_err());
        s.phase = Phase::Between;
        s.consume(event(0, Direction::Read, &[0, 1, 2, 3, 4, 5, 6, 7]), true)
            .unwrap();
        assert!(s.consume(event(0, Direction::Read, &[0]), true).is_err());
        assert!(
            s.consume(event(8, Direction::Read, &[8, 99]), true)
                .is_err()
        );
        s.consume(
            event(8, Direction::Read, &[8, 9, 10, 11, 12, 13, 14, 15]),
            true,
        )
        .unwrap();
        assert!(
            s.consume(event(16, Direction::Read, &[16, 0]), true)
                .is_err()
        );
        s.consume(event(16, Direction::Read, &[16]), true).unwrap();
    }
    #[test]
    fn state_result_must_be_fresh_and_complete_even_if_values_repeat() {
        let mut s = Scratch::new(0, 2).unwrap();
        s.phase = Phase::Init;
        let z = |at| event(at, Direction::Write, &[0; 8]);
        assert!(s.consume(z(0), true).is_err());
        s.consume(z(0), false).unwrap();
        assert!(s.consume(z(0), false).is_err());
        assert!(s.result(true).is_err());
        s.consume(z(8), false).unwrap();
        assert_eq!(s.result(true).unwrap(), [0, 0]);
        for _ in 0..2 {
            s.prepare().unwrap();
            s.phase = Phase::Step;
            assert!(s.consume(z(8), false).is_err());
            assert!(s.result(false).is_err());
            s.consume(z(16), false).unwrap();
            assert!(s.consume(z(16), false).is_err());
            s.consume(z(24), false).unwrap();
            assert_eq!(s.result(false).unwrap(), [0, 0]);
            assert!(s.prepare().is_err());
            assert!(s.consume(z(0), true).is_err());
            s.consume(event(16, Direction::Read, &[0; 8]), true)
                .unwrap();
            s.consume(event(24, Direction::Read, &[0; 8]), true)
                .unwrap();
            assert!(
                s.consume(event(24, Direction::Read, &[0; 8]), true)
                    .is_err()
            );
            s.consume(z(0), true).unwrap();
            assert!(s.consume(z(0), true).is_err());
            s.consume(z(8), true).unwrap();
        }
    }
    #[test]
    fn scratch_window_records_actual_machine_accesses_not_observer_inspection() {
        let base = super::super::STACK_TOP - 8192;
        let w = Window::new(base, 4224).unwrap();
        w.note(base, 1, Direction::Read, 0).unwrap();
        assert!(w.take().is_empty());
        w.begin();
        assert!(w.note(base - 1, 2, Direction::Read, 0).is_err());
        assert!(w.note(base + 4223, 2, Direction::Write, 0).is_err());
        w.note(base + 1, 1, Direction::Write, 7).unwrap();
        assert!(w.syscall_scratch(base - 20, 21).is_err());
        assert!(w.syscall_scratch(base - 20, 20).is_ok());
        let ops = w.take();
        assert_eq!(ops.len(), 1);
        assert_eq!(ops[0].offset, 1);
        assert_eq!(ops[0].bytes[0], 7);
        let map = super::super::byte_memory::ARENA_START;
        w.protected.set(Some((map, 17)));
        w.begin();
        assert!(w.mapped(map + 2, &[71], false).is_err());
        assert!(w.mapped(map + 1, &[0; 16], true).is_err());
        assert!(w.mapped(map + 17, &[0], false).is_ok());
        w.probe.set(Some((map, map + 2, 71, false)));
        w.begin();
        assert!(w.mapped(map + 1, &[71], false).is_err());
        assert!(w.mapped(map + 2, &[71], true).is_err());
        w.mapped(map + 2, &[71], false).unwrap();
        assert!(w.mapped(map + 2, &[71], false).is_err());
    }
}

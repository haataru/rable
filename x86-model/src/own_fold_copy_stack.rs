//! Explicit positive incoming stack lanes and fixed outgoing copies for the
//! separate conditional Copy ABI. Descriptor is retained beside original
//! source chronology; the actual CPU observes each copy, never substitutes
//! a staged or expected word for a machine access.
use super::{
    Activation, Cpu, FoldCopyCall, FoldCopyFrame, FoldCopyId, Instruction, K, M, R, Result,
    actual_word, address, err, exact_register, local, valid_disp,
};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackedCopyIngress {
    pub frame: FoldCopyId,
    pub ordinal: usize,
    pub load: usize,
    pub store: usize,
    pub end: usize,
    pub home: i32,
    pub incoming_offset: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackedCopyInstall {
    pub ordinal: usize,
    pub load: usize,
    pub store: usize,
    pub end: usize,
    pub stage: i32,
    pub outgoing: i32,
    pub caller_rsp_offset: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StackedCopyCall {
    pub caller: FoldCopyId,
    pub offset: usize,
    pub stack_start: usize,
    pub registers_start: usize,
    pub installs: Vec<StackedCopyInstall>,
}
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StackedCopyPlan {
    pub ingress: Vec<StackedCopyIngress>,
    pub calls: Vec<StackedCopyCall>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Lane {
    Incoming(StackedCopyIngress),
    Outgoing {
        call: usize,
        install: StackedCopyInstall,
    },
}
impl Lane {
    fn load(self) -> usize {
        match self {
            Self::Incoming(i) => i.load,
            Self::Outgoing { install, .. } => install.load,
        }
    }
    fn store(self) -> usize {
        match self {
            Self::Incoming(i) => i.store,
            Self::Outgoing { install, .. } => install.store,
        }
    }
    fn end(self) -> usize {
        match self {
            Self::Incoming(i) => i.end,
            Self::Outgoing { install, .. } => install.end,
        }
    }
    fn ordinal(self) -> usize {
        match self {
            Self::Incoming(i) => i.ordinal,
            Self::Outgoing { install, .. } => install.ordinal,
        }
    }
    fn source(self) -> i32 {
        match self {
            Self::Incoming(i) => i.incoming_offset as i32,
            Self::Outgoing { install, .. } => install.stage,
        }
    }
    fn destination(self) -> i32 {
        match self {
            Self::Incoming(i) => i.home,
            Self::Outgoing { install, .. } => install.outgoing,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub(super) struct WordStep {
    lane: Lane,
    store: bool,
    word: u64,
    addr: u64,
}
pub(super) enum StoreKind {
    Ingress,
    Outgoing,
}
impl WordStep {
    pub(super) fn completed_store(self) -> Option<StoreKind> {
        if !self.store {
            return None;
        }
        Some(match self.lane {
            Lane::Incoming(_) => StoreKind::Ingress,
            Lane::Outgoing { .. } => StoreKind::Outgoing,
        })
    }
    pub(super) fn positive_read(self) -> bool {
        matches!(self.lane, Lane::Incoming(_)) && !self.store
    }
}
/// Original proof-bound frame's stack sites, with mutually exclusive
/// instruction boundaries and complete capture/argument inventories.
pub(super) struct Catalog<'p> {
    loads: BTreeMap<(FoldCopyId, usize), Lane>,
    stores: BTreeMap<(FoldCopyId, usize), Lane>,
    calls: BTreeMap<(FoldCopyId, usize), &'p StackedCopyCall>,
    outgoing: BTreeMap<FoldCopyId, BTreeSet<i32>>,
}
fn local_home(f: &FoldCopyFrame, d: i32) -> bool {
    valid_disp(f, d) && d.unsigned_abs() as usize <= f.local_words * 8
}
impl<'p> Catalog<'p> {
    pub(super) fn new(
        plan: &'p StackedCopyPlan,
        frames: &BTreeMap<FoldCopyId, &FoldCopyFrame>,
        sites: &BTreeMap<(FoldCopyId, usize), &FoldCopyCall>,
    ) -> Result<Self> {
        if plan.ingress.len() > frames.len() * 7 || plan.calls.len() > sites.len() {
            return err("stacked Copy descriptor extent");
        }
        let mut c = Self {
            loads: BTreeMap::new(),
            stores: BTreeMap::new(),
            calls: BTreeMap::new(),
            outgoing: BTreeMap::new(),
        };
        for f in frames.values() {
            let mut ingress = plan
                .ingress
                .iter()
                .filter(|i| i.frame == f.id)
                .collect::<Vec<_>>();
            ingress.sort_by_key(|i| i.ordinal);
            if ingress.len() != f.wire_words.saturating_sub(6) {
                return err("stacked Copy ingress inventory");
            }
            let mut end = super::prologue_end(f);
            let mut homes = BTreeSet::new();
            for (index, i) in ingress.into_iter().enumerate() {
                if i.ordinal != index + 6
                    || i.incoming_offset != 16 + 8 * index
                    || !local_home(f, i.home)
                    || !homes.insert(i.home)
                    || f.local_writes.get(&i.store) != Some(&i.home)
                    || i.end > f.entry_jump
                    || i.load < end
                {
                    return err("stacked Copy exact positive ingress geometry");
                }
                c.insert(f, Lane::Incoming(*i))?;
                end = i.end;
            }
        }
        if c.loads.len() != plan.ingress.len() {
            return err("stacked Copy extra ingress owner");
        }
        for (&(id, offset), s) in sites {
            let f = frames[&id];
            let child = frames[&s.callee];
            let mut calls = plan
                .calls
                .iter()
                .filter(|q| q.caller == id && q.offset == offset);
            let stack = child.wire_words.saturating_sub(6);
            if stack == 0 {
                if calls.next().is_some() {
                    return err("stacked Copy register call has outgoing capture");
                }
                continue;
            }
            let q = calls
                .next()
                .ok_or("stacked Copy exact outgoing packet missing")?;
            if calls.next().is_some()
                || q.installs.len() != stack
                || q.stack_start >= q.registers_start
                || q.registers_start > offset
                || c.calls.insert((id, offset), q).is_some()
            {
                return err("stacked Copy exact outgoing packet inventory");
            }
            let mut expected = q.stack_start;
            let mut stages = BTreeSet::new();
            for (j, i) in q.installs.iter().enumerate() {
                let want = -(f.frame_bytes as i32) + 8 * (j as i32);
                if i.ordinal != j + 6
                    || i.caller_rsp_offset != j * 8
                    || i.outgoing != want
                    || !valid_disp(f, want)
                    || local_home(f, want)
                    || !valid_disp(f, i.stage)
                    || local_home(f, i.stage)
                    || !stages.insert(i.stage)
                    || i.load != expected
                    || i.end > q.registers_start
                {
                    return err("stacked Copy exact outgoing packet geometry/order");
                }
                expected = i.end;
                c.outgoing.entry(id).or_default().insert(i.outgoing);
                c.insert(
                    f,
                    Lane::Outgoing {
                        call: offset,
                        install: *i,
                    },
                )?;
            }
            if expected != q.registers_start {
                return err("stacked Copy outgoing packet ends before registers");
            }
        }
        if c.calls.len() != plan.calls.len() {
            return err("stacked Copy extra call capture");
        }
        for (&site, s) in sites {
            let Some(owned) = c.outgoing.get(&site.0) else {
                continue;
            };
            let callee = frames[&s.callee];
            if c.calls
                .get(&site)
                .is_some_and(|q| q.installs.iter().any(|i| owned.contains(&i.stage)))
                || s.hidden_base.is_some_and(|base| {
                    (0..callee.hidden_words.unwrap_or(0))
                        .any(|lane| owned.contains(&(base + lane as i32 * 8)))
                })
            {
                return err("stacked Copy outgoing aliases stage/result bank");
            }
        }
        Ok(c)
    }
    fn insert(&mut self, f: &FoldCopyFrame, lane: Lane) -> Result<()> {
        let load = lane.load();
        let store = lane.store();
        let end = lane.end();
        if load.checked_add(7) != Some(store)
            || store.checked_add(7) != Some(end)
            || end as u64 > f.end - f.start
            || self.stores.contains_key(&(f.id, load))
            || self.loads.contains_key(&(f.id, store))
            || self.loads.insert((f.id, load), lane).is_some()
            || self.stores.insert((f.id, store), lane).is_some()
        {
            return err("stacked Copy capture instruction geometry/overlap");
        }
        Ok(())
    }
    fn at(&self, id: FoldCopyId, at: usize) -> Option<(Lane, bool)> {
        self.loads
            .get(&(id, at))
            .map(|l| (*l, false))
            .or_else(|| self.stores.get(&(id, at)).map(|l| (*l, true)))
    }
    pub(super) fn validate(&self, f: &FoldCopyFrame, off: usize, i: &Instruction) -> Result<()> {
        if let Some((lane, store)) = self.at(f.id, off) {
            let d = if store {
                lane.destination()
            } else {
                lane.source()
            };
            let (memory, reg) = if store { (0, 1) } else { (1, 0) };
            if i.mnemonic() != M::Mov
                || i.op_kind(memory) != K::Memory
                || !exact_register(i, reg, R::RAX)
                || i.memory_base() != R::RBP
                || i.memory_index() != R::None
                || i.memory_displacement64() as i64 != i64::from(d)
                || Cpu::width(i, memory)? != 8
                || i.len() != 7
            {
                return err("stacked Copy actual load/store opcode geometry");
            }
        } else if (i.op0_kind() == K::Memory || i.op1_kind() == K::Memory)
            && i.memory_base() == R::RBP
        {
            let d = i.memory_displacement64() as i64;
            if d >= 0
                || i32::try_from(d)
                    .ok()
                    .is_some_and(|d| self.outgoing.get(&f.id).is_some_and(|s| s.contains(&d)))
            {
                return err("stacked Copy unlisted actual positive/outgoing access");
            }
        }
        Ok(())
    }
    pub(super) fn coverage(&self, id: FoldCopyId, offsets: &BTreeSet<usize>) -> Result<()> {
        if self
            .loads
            .keys()
            .chain(self.stores.keys())
            .any(|(f, at)| *f == id && !offsets.contains(at))
        {
            return err("stacked Copy capture not actual instruction boundary");
        }
        Ok(())
    }
    pub(super) fn before(
        &self,
        f: &FoldCopyFrame,
        a: &Activation,
        off: usize,
        cpu: &Cpu<'_>,
    ) -> Result<Option<WordStep>> {
        let state = &a.stack;
        if off >= f.entry_jump && state.received != a.incoming.len() {
            return err("stacked Copy body entered without exact incoming copies");
        }
        let Some((lane, store)) = self.at(f.id, off) else {
            if state.pending.is_some() {
                return err("stacked Copy split load/store epoch");
            }
            if let Some((site, n)) = state.outgoing {
                let q = self.calls[&(f.id, site)];
                if n != q.installs.len() || off < q.registers_start || off > site {
                    return err("stacked Copy outgoing epoch escaped exact packet");
                }
            }
            return Ok(None);
        };
        let addr = address(
            a.rbp,
            if store {
                lane.destination()
            } else {
                lane.source()
            },
        )?;
        if cpu.reg(R::RBP)? != a.rbp
            || !addr.is_multiple_of(8)
            || cpu.reg(R::RSP)? != a.rbp - f.frame_bytes as u64
        {
            return err("stacked Copy actual activation geometry");
        }
        let word = if store {
            let (prior, w) = state
                .pending
                .ok_or("stacked Copy store without current load")?;
            if prior != lane || cpu.reg(R::RAX)? != w {
                return err("stacked Copy actual current word differs");
            }
            w
        } else {
            if state.pending.is_some() {
                return err("stacked Copy duplicate load before store");
            }
            match lane {
                Lane::Incoming(i) => {
                    let index = i.ordinal - 6;
                    if index != state.received || addr != a.caller_sp + index as u64 * 8 {
                        return err("stacked Copy incoming epoch/slot differs");
                    }
                    let w = *a
                        .incoming
                        .get(index)
                        .ok_or("stacked Copy original incoming word absent")?;
                    if cpu.mem(addr, 8)? != w {
                        return err("stacked Copy actual positive incoming word differs");
                    }
                    w
                }
                Lane::Outgoing { call, install: i } => {
                    let q = self.calls[&(f.id, call)];
                    let next = if let Some((site, n)) = state.outgoing {
                        if site != call {
                            return err("stacked Copy mixed outgoing call epochs");
                        }
                        n
                    } else {
                        0
                    };
                    if q.installs.get(next) != Some(&i) || addr != local(a.rbp, f, i.stage)? {
                        return err("stacked Copy outgoing source order differs");
                    }
                    cpu.mem(addr, 8)?
                }
            }
        };
        Ok(Some(WordStep {
            lane,
            store,
            word,
            addr,
        }))
    }
    pub(super) fn check_call(
        &self,
        f: &FoldCopyFrame,
        a: &Activation,
        offset: usize,
    ) -> Result<()> {
        let expected = self
            .calls
            .get(&(f.id, offset))
            .map(|q| (offset, q.installs.len()));
        if a.stack.pending.is_some() || a.stack.outgoing != expected {
            return err("stacked Copy current outgoing packet incomplete or stale");
        }
        Ok(())
    }
}
#[derive(Default)]
pub(super) struct State {
    received: usize,
    pending: Option<(Lane, u64)>,
    outgoing: Option<(usize, usize)>,
}
impl State {
    pub(super) fn complete(&self) -> bool {
        self.pending.is_none() && self.outgoing.is_none()
    }
    pub(super) fn consumed(&mut self) {
        self.outgoing = None;
    }
    pub(super) fn after(&mut self, cpu: &Cpu<'_>, step: WordStep) -> Result<()> {
        if step.store {
            actual_word(cpu, step.addr, step.word)?;
            self.pending = None;
            match step.lane {
                Lane::Incoming(_) => self.received += 1,
                Lane::Outgoing { call, .. } => {
                    self.outgoing = Some((call, step.lane.ordinal() - 5))
                }
            }
        } else {
            if cpu.reg(R::RAX)? != step.word {
                return err("stacked Copy actual loaded RAX differs");
            }
            self.pending = Some((step.lane, step.word));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Decoder, DecoderOptions, FoldCopyBlock, FoldCopyBranch, FoldCopyNamespace};
    fn id(index: usize) -> FoldCopyId {
        FoldCopyId {
            namespace: FoldCopyNamespace::Fold,
            source: index,
            observer: index,
        }
    }
    fn frame(index: usize, wire_words: usize) -> FoldCopyFrame {
        FoldCopyFrame {
            id: id(index),
            start: 0x1000 + index as u64 * 0x100,
            end: 0x1100 + index as u64 * 0x100,
            frame_bytes: 128,
            wire_words,
            hidden_words: None,
            local_words: 8,
            entry_block: 0,
            entry_jump: 46,
            blocks: BTreeMap::from([(
                50,
                FoldCopyBlock {
                    block: 0,
                    live: true,
                    ranked: false,
                },
            )]),
            branches: BTreeMap::from([(
                46,
                FoldCopyBranch {
                    target: 50,
                    conditional: false,
                    source: None,
                },
            )]),
            checkpoints: BTreeSet::from([25, 39, 50]),
            local_writes: BTreeMap::from([(25, -56), (39, -64)]),
            hidden_stores: BTreeMap::new(),
            return_sites: BTreeMap::from([(250, 0)]),
            traps: BTreeSet::new(),
        }
    }
    fn lane(ordinal: usize, load: usize, home: i32) -> StackedCopyIngress {
        StackedCopyIngress {
            frame: id(1),
            ordinal,
            load,
            store: load + 7,
            end: load + 14,
            home,
            incoming_offset: 16 + 8 * (ordinal - 6),
        }
    }
    fn install(ordinal: usize, load: usize, stage: i32, outgoing: i32) -> StackedCopyInstall {
        StackedCopyInstall {
            ordinal,
            load,
            store: load + 7,
            end: load + 14,
            stage,
            outgoing,
            caller_rsp_offset: 8 * (ordinal - 6),
        }
    }
    fn packet() -> StackedCopyPlan {
        StackedCopyPlan {
            ingress: vec![lane(6, 18, -56), lane(7, 32, -64)],
            calls: vec![StackedCopyCall {
                caller: id(0),
                offset: 110,
                stack_start: 60,
                registers_start: 88,
                installs: vec![install(6, 60, -72, -128), install(7, 74, -80, -120)],
            }],
        }
    }
    fn decode(bytes: &[u8], off: usize) -> Instruction {
        Decoder::with_ip(64, bytes, off as u64, DecoderOptions::NONE).decode()
    }
    #[test]
    fn exact_stacked_geometry_and_real_instruction_decode_diagnostics() {
        let mut parent = frame(0, 0);
        parent.checkpoints = BTreeSet::from([50]);
        parent.local_writes.clear();
        let child = frame(1, 8);
        let frames = BTreeMap::from([(id(0), &parent), (id(1), &child)]);
        let site = FoldCopyCall {
            caller: id(0),
            offset: 110,
            callee: id(1),
            hidden_base: None,
        };
        let sites = BTreeMap::from([((id(0), 110), &site)]);
        let p = packet();
        let c = Catalog::new(&p, &frames, &sites).unwrap();
        // These are actual instructions decoded independently, not execution or
        // original-source authority. The linked route must separately prove it.
        let a = decode(&[0x48, 0x8b, 0x85, 16, 0, 0, 0], 18);
        let b = decode(&[0x48, 0x89, 0x85, 200, 255, 255, 255], 25);
        c.validate(&child, 18, &a).unwrap();
        c.validate(&child, 25, &b).unwrap();
        assert!(c.validate(&child, 32, &a).is_err());
        assert!(c.validate(&child, 100, &a).is_err());
        assert!(
            c.validate(
                &parent,
                67,
                &decode(&[0x48, 0x89, 0x85, 128, 255, 255, 255], 67)
            )
            .is_ok()
        );
        assert!(
            c.validate(
                &parent,
                68,
                &decode(&[0x48, 0x89, 0x85, 128, 255, 255, 255], 68)
            )
            .is_err()
        );
        assert!(c.coverage(id(1), &BTreeSet::from([18, 25, 32, 39])).is_ok());
        assert!(c.coverage(id(1), &BTreeSet::from([18, 32, 39])).is_err());
        let mut bad = p.clone();
        bad.ingress[1].incoming_offset = 16;
        assert!(Catalog::new(&bad, &frames, &sites).is_err());
        let mut bad = p.clone();
        bad.ingress.pop();
        assert!(Catalog::new(&bad, &frames, &sites).is_err());
        let mut bad = p.clone();
        bad.calls[0].installs[1].outgoing = -128;
        assert!(Catalog::new(&bad, &frames, &sites).is_err());
        let mut bad = p.clone();
        bad.calls[0].installs[0].stage = -120;
        assert!(Catalog::new(&bad, &frames, &sites).is_err());
        let mut bad = p.clone();
        bad.calls[0].installs.swap(0, 1);
        assert!(Catalog::new(&bad, &frames, &sites).is_err());
    }
}

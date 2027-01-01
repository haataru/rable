//! Opt-in exact fixed shared-array private call model. Only data execution
//! by the existing CPU; no generic pointer admission or process launch.
use super::{Cpu, ElfObservation, Flags, Image, R, Reg, STACK_TOP, err};
use std::collections::{BTreeMap, BTreeSet};

const BASE: u64 = 0x400000 + 176;
const BODY: u64 = BASE + 17;
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FixedSharedArrayOp {
    Immediate {
        slot: usize,
        word: u64,
    },
    Move {
        from: usize,
        to: usize,
    },
    Borrow {
        statement: usize,
        owner: usize,
        first: usize,
        len: usize,
        dest: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FixedSharedArrayPlan {
    pub frame_words: usize,
    pub original_root: usize,
    pub original_helper: usize,
    pub helper_offset: usize,
    pub helper_len: usize,
    pub helper_index: usize,
    pub ops: Vec<FixedSharedArrayOp>,
    pub result_slot: usize,
}
/// Original runtime-index shared fixed-array profile. Per-call index
/// roles refer to separately staged source values, never emitter-selected
/// constants. The existing constant-index plan remains a distinct entry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DynamicFixedSharedArrayPlan {
    pub frame_words: usize,
    pub original_root: usize,
    pub original_helper: usize,
    pub helper_offset: usize,
    pub helper_len: usize,
    pub ops: Vec<FixedSharedArrayOp>,
    pub index_slots: BTreeMap<usize, usize>,
    pub result_slot: usize,
}
#[derive(Clone, Copy)]
enum IndexRoles<'a> {
    Constant(usize),
    Runtime(&'a BTreeMap<usize, usize>),
}
struct ViewPlan<'a> {
    frame_words: usize,
    original_root: usize,
    original_helper: usize,
    helper_offset: usize,
    helper_len: usize,
    ops: &'a [FixedSharedArrayOp],
    index: IndexRoles<'a>,
    result_slot: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FixedSharedRead {
    pub statement: usize,
    pub owner: usize,
    pub words: Vec<u64>,
    pub index: usize,
    pub result: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FixedSharedArrayObservation {
    pub elf: ElfObservation,
    pub reads: Vec<FixedSharedRead>,
}
pub(super) fn disp(slot: usize, n: usize) -> Result<[u8; 4], String> {
    if slot >= n {
        return err("fixed shared frame slot outside extent");
    }
    Ok((-((slot as i32 + 1) * 8)).to_le_bytes())
}
pub(super) fn snapshot(cpu: &Cpu<'_>, lo: u64, hi: u64) -> Result<Vec<Option<u8>>, String> {
    if lo > hi || hi > STACK_TOP || hi - lo > 4096 {
        return err("fixed shared snapshot extent");
    }
    Ok((lo..hi).map(|p| cpu.stack.get(&p).copied()).collect())
}
pub(super) fn slot_addr(base: u64, slot: usize) -> Result<u64, String> {
    base.checked_sub(8 * (slot as u64 + 1))
        .ok_or_else(|| "fixed shared slot underflow".into())
}
pub(super) fn frame_word(cpu: &Cpu<'_>, base: u64, slot: usize) -> Result<u64, String> {
    cpu.mem(slot_addr(base, slot)?, 8)
}
pub(super) struct Watch<'a> {
    pub(super) cpu: Cpu<'a>,
    pub(super) bytes: &'a [u8],
    pub(super) fuel: u64,
    pub(super) steps: u64,
}
impl Watch<'_> {
    pub(super) fn exact(&mut self, expected: &[u8]) -> Result<Option<u64>, String> {
        if self.steps >= self.fuel {
            return err("fixed shared model fuel");
        }
        let at = usize::try_from(self.cpu.ip.checked_sub(0x400000).ok_or("PC underflow")?)
            .map_err(|_| "PC overflow")?;
        let i = self.cpu.image.instr(self.cpu.ip)?;
        if i.len() != expected.len() || self.bytes.get(at..at + expected.len()) != Some(expected) {
            return err("fixed shared decoded instruction differs");
        }
        self.steps += 1;
        self.cpu.step(&i)
    }
    pub(super) fn one(&mut self, expected: &[u8]) -> Result<(), String> {
        if self.exact(expected)?.is_some() {
            return err("fixed shared early exit");
        }
        Ok(())
    }
    pub(super) fn load(&mut self, slot: usize, n: usize) -> Result<(), String> {
        let mut b = [0x48, 0x8b, 0x85, 0, 0, 0, 0];
        b[3..].copy_from_slice(&disp(slot, n)?);
        self.one(&b)
    }
    pub(super) fn store(&mut self, slot: usize, n: usize) -> Result<(), String> {
        let mut b = [0x48, 0x89, 0x85, 0, 0, 0, 0];
        b[3..].copy_from_slice(&disp(slot, n)?);
        self.one(&b)
    }
    pub(super) fn epilogue(&mut self) -> Result<(), String> {
        self.one(&[0x48, 0x89, 0xec])?;
        self.one(&[0x5d])?;
        self.one(&[0xc3])
    }
}
#[doc(hidden)]
pub fn model_closed_o0_fixed_shared_array(
    bytes: &[u8],
    fuel: u64,
    p: &FixedSharedArrayPlan,
) -> Result<FixedSharedArrayObservation, String> {
    model_fixed_shared(
        bytes,
        fuel,
        &ViewPlan {
            frame_words: p.frame_words,
            original_root: p.original_root,
            original_helper: p.original_helper,
            helper_offset: p.helper_offset,
            helper_len: p.helper_len,
            ops: &p.ops,
            index: IndexRoles::Constant(p.helper_index),
            result_slot: p.result_slot,
        },
    )
}
#[doc(hidden)]
pub fn model_closed_o0_dynamic_fixed_shared_array(
    bytes: &[u8],
    fuel: u64,
    p: &DynamicFixedSharedArrayPlan,
) -> Result<FixedSharedArrayObservation, String> {
    model_fixed_shared(
        bytes,
        fuel,
        &ViewPlan {
            frame_words: p.frame_words,
            original_root: p.original_root,
            original_helper: p.original_helper,
            helper_offset: p.helper_offset,
            helper_len: p.helper_len,
            ops: &p.ops,
            index: IndexRoles::Runtime(&p.index_slots),
            result_slot: p.result_slot,
        },
    )
}
fn runtime_index_roles(p: &ViewPlan<'_>, indices: &BTreeMap<usize, usize>) -> Result<(), String> {
    let mut owners = BTreeMap::<usize, (usize, usize)>::new();
    let mut sites = BTreeSet::new();
    for op in p.ops {
        let FixedSharedArrayOp::Borrow {
            statement,
            owner,
            first,
            len,
            ..
        } = *op
        else {
            continue;
        };
        if len != p.helper_len || !sites.insert(statement) {
            return err("dynamic fixed shared exact owner/call inventory");
        }
        let end = first
            .checked_add(len)
            .filter(|&n| n <= p.frame_words)
            .ok_or("dynamic fixed shared owner extent")?;
        if let Some(region) = owners.get(&owner) {
            if *region != (first, end) {
                return err("dynamic fixed shared repeated owner changed region");
            }
        } else {
            if owners.values().any(|&(from, to)| first < to && from < end) {
                return err("dynamic fixed shared distinct owner regions overlap");
            }
            owners.insert(owner, (first, end));
        }
    }
    if sites.is_empty() || indices.keys().copied().collect::<BTreeSet<_>>() != sites {
        return err("dynamic fixed shared index inventory differs");
    }
    if p.result_slot >= p.frame_words
        || owners
            .values()
            .any(|&(from, to)| (from..to).contains(&p.result_slot))
    {
        return err("dynamic fixed shared result aliases owner");
    }
    let destinations = p
        .ops
        .iter()
        .filter_map(|op| match op {
            FixedSharedArrayOp::Borrow { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    for (n, op) in p.ops.iter().enumerate() {
        if let FixedSharedArrayOp::Borrow {
            statement, dest, ..
        } = *op
        {
            let i = *indices
                .get(&statement)
                .ok_or("dynamic fixed shared missing index")?;
            if destinations.contains(&i)
                || [i, dest].iter().any(|&slot| {
                    slot >= p.frame_words
                        || owners
                            .values()
                            .any(|&(from, to)| (from..to).contains(&slot))
                })
            {
                return err("dynamic fixed shared index/result aliases owner or peer");
            }
            // Every call must use a freshly staged runtime argument; a
            // previous equal value in a role cannot stand in for the
            // current source index. The decoder will check the actual
            // Immediate/Move and load, not only this inventory.
            if !n
                .checked_sub(1)
                .and_then(|at| p.ops.get(at))
                .is_some_and(|op| match op {
                    FixedSharedArrayOp::Immediate { slot, .. } => *slot == i,
                    FixedSharedArrayOp::Move { to, from } => *to == i && *from != i,
                    _ => false,
                })
            {
                return err("dynamic fixed shared missing fresh index stage");
            }
        }
    }
    Ok(())
}
fn model_fixed_shared(
    bytes: &[u8],
    fuel: u64,
    p: &ViewPlan<'_>,
) -> Result<FixedSharedArrayObservation, String> {
    let dynamic = matches!(p.index, IndexRoles::Runtime(_));
    let leaf_bytes = if dynamic {
        4 + 10 + 3 + 3 + 6 + 4 + 5 + 2
    } else {
        16
    };
    if !(1..=256).contains(&p.frame_words)
        || p.original_root >= 2
        || p.original_helper >= 2
        || p.original_root == p.original_helper
        || !(1..=256).contains(&p.helper_len)
        || matches!(p.index,IndexRoles::Constant(i) if i>=p.helper_len)
        || p.ops.len() > 16_384
        || fuel > 100_000
        || !(193 + 16..=1024 * 1024).contains(&bytes.len())
        || p.helper_offset.checked_add(193 + leaf_bytes) != Some(bytes.len())
    {
        return err("fixed shared plan bounds");
    }
    if let IndexRoles::Runtime(indices) = p.index {
        runtime_index_roles(p, indices)?;
        if bytes.get(bytes.len() - 2..) != Some(&[0x0f, 0x0b]) {
            return err("dynamic fixed shared terminal trap envelope");
        }
    }
    // Independent canonical ELF and startup extent, not the emitter reader.
    let mut h = [0; 176];
    let mut put = |at: usize, data: &[u8]| h[at..at + data.len()].copy_from_slice(data);
    put(0, b"\x7fELF\x02\x01\x01");
    put(16, &2u16.to_le_bytes());
    put(18, &62u16.to_le_bytes());
    put(20, &1u32.to_le_bytes());
    put(24, &BASE.to_le_bytes());
    put(32, &64u64.to_le_bytes());
    put(52, &64u16.to_le_bytes());
    put(54, &56u16.to_le_bytes());
    put(56, &2u16.to_le_bytes());
    put(64, &1u32.to_le_bytes());
    put(68, &5u32.to_le_bytes());
    put(80, &0x400000u64.to_le_bytes());
    put(88, &0x400000u64.to_le_bytes());
    put(96, &(bytes.len() as u64).to_le_bytes());
    put(104, &(bytes.len() as u64).to_le_bytes());
    put(112, &4096u64.to_le_bytes());
    put(120, &0x6474e551u32.to_le_bytes());
    put(124, &6u32.to_le_bytes());
    put(168, &16u64.to_le_bytes());
    if bytes[..176] != h
        || bytes[176..193]
            != [
                0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
            ]
    {
        return err("fixed shared exact ELF envelope");
    }
    let image = Image::new(bytes, None)?;
    let cpu = Cpu {
        r: [Reg::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: vec![],
        memory: None,
        stdio: None,
        stream: None,
        bulk: None,
        file: None,
        xmm: [None; 16],
        flags: Flags::default(),
        ip: image.entry,
        image,
    };
    let mut w = Watch {
        cpu,
        bytes,
        fuel,
        steps: 0,
    };
    w.cpu.setreg(R::RSP, STACK_TOP)?;
    w.cpu.setreg(R::RBP, 0)?;
    // Distinct nonzero preserved-register values catch accidental clearing,
    // register interchange or source-specific equal-value shortcuts.
    let preserved = [
        (R::RBX, 0x1234_5678_9abc_def0),
        (R::R12, 0x0fed_cba9_8765_4321),
        (R::R13, 0x1357_9bdf_2468_ace0),
        (R::R14, 0xface_b00c_dead_beef),
        (R::R15, 0x0123_4567_7654_3210),
    ];
    for (reg, word) in preserved {
        w.cpu.setreg(reg, word)?;
    }
    w.one(&[0xe8, 12, 0, 0, 0])?;
    if w.cpu.ip != BODY || w.cpu.reg(R::RSP)? != STACK_TOP - 8 {
        return err("fixed shared root entry");
    }
    w.one(&[0x55])?;
    w.one(&[0x48, 0x89, 0xe5])?;
    let frame_bytes = (p.frame_words * 8).next_multiple_of(16);
    let mut sub = [0x48, 0x81, 0xec, 0, 0, 0, 0];
    sub[3..].copy_from_slice(&(frame_bytes as u32).to_le_bytes());
    w.one(&sub)?;
    let base = w.cpu.reg(R::RBP)?;
    let sp = w.cpu.reg(R::RSP)?;
    if base != STACK_TOP - 16 || sp != base - frame_bytes as u64 || sp % 16 != 0 {
        return err("fixed shared root frame alignment");
    }
    let mut init = BTreeSet::new();
    let mut reads = vec![];
    let mut sites = BTreeSet::new();
    let helper = BODY + p.helper_offset as u64;
    for op in p.ops {
        if w.cpu.ip >= helper || w.cpu.reg(R::RBP)? != base || w.cpu.reg(R::RSP)? != sp {
            return err("fixed shared active root geometry");
        }
        match *op {
            FixedSharedArrayOp::Immediate { slot, word } => {
                let mut m = [0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0];
                m[2..].copy_from_slice(&word.to_le_bytes());
                w.one(&m)?;
                w.store(slot, p.frame_words)?;
                if frame_word(&w.cpu, base, slot)? != word {
                    return err("fixed shared immediate store");
                }
                init.insert(slot);
            }
            FixedSharedArrayOp::Move { from, to } => {
                if !init.contains(&from) {
                    return err("fixed shared uninitialized source");
                }
                let value = frame_word(&w.cpu, base, from)?;
                w.load(from, p.frame_words)?;
                w.store(to, p.frame_words)?;
                if frame_word(&w.cpu, base, to)? != value {
                    return err("fixed shared moved word differs");
                }
                init.insert(to);
            }
            FixedSharedArrayOp::Borrow {
                statement,
                owner,
                first,
                len,
                dest,
            } => {
                let end = first
                    .checked_add(len)
                    .filter(|&n| n <= p.frame_words)
                    .ok_or("fixed shared owner extent")?;
                if len != p.helper_len
                    || !sites.insert(statement)
                    || (first..end).contains(&dest)
                    || (first..end).any(|s| !init.contains(&s))
                {
                    return err("fixed shared owner/source call role differs");
                }
                let words = (first..end)
                    .rev()
                    .map(|s| frame_word(&w.cpu, base, s))
                    .collect::<Result<Vec<_>, _>>()?;
                let before = snapshot(&w.cpu, sp, STACK_TOP)?;
                let pointer = slot_addr(base, end - 1)?;
                let mut lea = [0x48, 0x8d, 0xbd, 0, 0, 0, 0];
                lea[3..].copy_from_slice(&disp(end - 1, p.frame_words)?);
                w.one(&lea)?;
                if w.cpu.reg(R::RDI)? != pointer {
                    return err("fixed shared ascending owner pointer differs");
                }
                let index = match p.index {
                    IndexRoles::Constant(index) => index,
                    IndexRoles::Runtime(indices) => {
                        let slot = *indices
                            .get(&statement)
                            .ok_or("dynamic fixed shared index role absent")?;
                        if !init.contains(&slot) {
                            return err("dynamic fixed shared index not initialized");
                        }
                        let raw = frame_word(&w.cpu, base, slot)?;
                        let index = usize::try_from(raw)
                            .ok()
                            .filter(|&i| i < len)
                            .ok_or("dynamic fixed shared index outside owner")?;
                        let mut load = [0x48, 0x8b, 0xb5, 0, 0, 0, 0];
                        load[3..].copy_from_slice(&disp(slot, p.frame_words)?);
                        w.one(&load)?;
                        if w.cpu.reg(R::RSI)? != raw {
                            return err("dynamic fixed shared actual index transport");
                        }
                        index
                    }
                };
                let resume = w.cpu.ip + 5;
                let delta = i32::try_from(helper as i64 - resume as i64)
                    .map_err(|_| "fixed shared relocation")?;
                let mut call = [0xe8, 0, 0, 0, 0];
                call[1..].copy_from_slice(&delta.to_le_bytes());
                w.one(&call)?;
                if w.cpu.ip != helper
                    || w.cpu.reg(R::RSP)? != sp - 8
                    || w.cpu.mem(sp - 8, 8)? != resume
                {
                    return err("fixed shared actual direct call differs");
                }
                w.one(&[0x55])?;
                w.one(&[0x48, 0x89, 0xe5])?;
                if w.cpu.reg(R::RBP)? != sp - 16 || w.cpu.reg(R::RDI)? != pointer {
                    return err("fixed shared helper home geometry");
                }
                let address = pointer
                    .checked_add((index * 8) as u64)
                    .ok_or("fixed shared address overflow")?;
                if dynamic {
                    if w.cpu.reg(R::RSI)? != index as u64 {
                        return err("dynamic fixed shared formal index differs");
                    }
                    let mut imm = [0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0];
                    imm[2..].copy_from_slice(&(len as u64).to_le_bytes());
                    w.one(&imm)?;
                    w.one(&[0x48, 0x89, 0xf1])?; // RCX = runtime formal RSI
                    w.one(&[0x48, 0x39, 0xc1])?; // CMP RCX,RAX; unsigned index < fixed extent
                    let trap = 0x400000 + bytes.len() as u64 - 2;
                    let after = w.cpu.ip + 6;
                    let delta = i32::try_from(trap as i64 - after as i64)
                        .map_err(|_| "dynamic fixed shared guard displacement")?;
                    let mut branch = [0x0f, 0x83, 0, 0, 0, 0];
                    branch[2..].copy_from_slice(&delta.to_le_bytes());
                    w.one(&branch)?;
                    if w.cpu.ip != after {
                        return err("dynamic fixed shared bounds guard failed");
                    }
                    let i = w.cpu.image.instr(w.cpu.ip)?;
                    if w.cpu.addr(&i)? != address {
                        return err("dynamic fixed shared decoded read address differs");
                    }
                    w.one(&[0x48, 0x8b, 0x04, 0xf7])?;
                    if w.cpu.ip + 5 != trap {
                        return err("dynamic fixed shared leaf extent differs");
                    }
                } else {
                    let mut read = [0x48, 0x8b, 0x87, 0, 0, 0, 0];
                    read[3..].copy_from_slice(&((index * 8) as i32).to_le_bytes());
                    let i = w.cpu.image.instr(w.cpu.ip)?;
                    if w.cpu.addr(&i)? != address {
                        return err("fixed shared actual relative read address differs");
                    }
                    w.one(&read)?;
                }
                let value = w.cpu.reg(R::RAX)?;
                if value != words[index] {
                    return err("fixed shared actual borrowed cell differs");
                }
                w.epilogue()?;
                if w.cpu.ip != resume
                    || w.cpu.reg(R::RSP)? != sp
                    || w.cpu.reg(R::RBP)? != base
                    || snapshot(&w.cpu, sp, STACK_TOP)? != before
                {
                    return err("fixed shared callee changed caller/owner");
                }
                for (reg, word) in preserved {
                    if w.cpu.reg(reg)? != word {
                        return err("fixed shared preserved register differs");
                    }
                }
                w.store(dest, p.frame_words)?;
                if frame_word(&w.cpu, base, dest)? != value {
                    return err("fixed shared return destination differs");
                }
                init.insert(dest);
                reads.push(FixedSharedRead {
                    statement,
                    owner,
                    words,
                    index,
                    result: value,
                });
            }
        }
        if w.cpu.ip >= helper {
            return err("fixed shared root action crossed helper");
        }
    }
    if reads.is_empty() || !init.contains(&p.result_slot) {
        return err("fixed shared missing source call/result");
    }
    let expected = frame_word(&w.cpu, base, p.result_slot)?;
    w.load(p.result_slot, p.frame_words)?;
    if w.cpu.ip + 5 != helper {
        return err("fixed shared root body extent");
    }
    w.epilogue()?;
    if w.cpu.ip != BASE + 5
        || w.cpu.reg(R::RSP)? != STACK_TOP
        || w.cpu.reg(R::RBP)? != 0
        || w.cpu.reg(R::RAX)? != expected
    {
        return err("fixed shared root return differs");
    }
    for (reg, word) in preserved {
        if w.cpu.reg(reg)? != word {
            return err("fixed shared root preserved register differs");
        }
    }
    w.one(&[0x48, 0x89, 0xc7])?;
    w.one(&[0xb8, 60, 0, 0, 0])?;
    let exit = w.exact(&[0x0f, 0x05])?.ok_or("fixed shared missing exit")?;
    if exit != expected {
        return err("fixed shared full exit differs");
    }
    Ok(FixedSharedArrayObservation {
        elf: ElfObservation {
            exit: exit as u8,
            exit_arg: exit,
            instructions: w.steps,
        },
        reads,
    })
}

#[cfg(test)]
mod dynamic_role_tests {
    use super::*;
    #[test]
    fn dynamic_fixed_shared_runtime_index_inventory_and_owner_region_alias_rejected() {
        let borrow = |statement, owner, first| FixedSharedArrayOp::Borrow {
            statement,
            owner,
            first,
            len: 2,
            dest: 5,
        };
        let stage = FixedSharedArrayOp::Immediate { slot: 4, word: 1 };
        let ops = [
            stage.clone(),
            borrow(0, 0, 0),
            stage.clone(),
            borrow(1, 1, 2),
            stage.clone(),
            borrow(2, 0, 0),
        ];
        let indices = BTreeMap::from([(0, 4), (1, 4), (2, 4)]);
        let p = ViewPlan {
            frame_words: 6,
            original_root: 0,
            original_helper: 1,
            helper_offset: 32,
            helper_len: 2,
            ops: &ops,
            index: IndexRoles::Runtime(&indices),
            result_slot: 5,
        };
        runtime_index_roles(&p, &indices).unwrap();
        let bad = BTreeMap::from([(0, 4), (1, 2), (2, 4)]);
        assert!(runtime_index_roles(&p, &bad).is_err());
        let bad = BTreeMap::from([(0, 4), (1, 4)]);
        assert!(runtime_index_roles(&p, &bad).is_err());
        let bad = BTreeMap::from([(0, 4), (1, 4), (2, 5)]);
        assert!(runtime_index_roles(&p, &bad).is_err());
        let ops_bad = [
            stage.clone(),
            borrow(0, 0, 0),
            stage.clone(),
            borrow(1, 1, 1),
            stage.clone(),
            borrow(2, 0, 0),
        ];
        let q = ViewPlan { ops: &ops_bad, ..p };
        assert!(runtime_index_roles(&q, &indices).is_err());
        let ops_bad = [
            stage.clone(),
            borrow(0, 0, 0),
            stage.clone(),
            borrow(1, 1, 2),
            stage.clone(),
            borrow(2, 0, 2),
        ];
        let q = ViewPlan { ops: &ops_bad, ..q };
        assert!(runtime_index_roles(&q, &indices).is_err());
        let stale = [
            stage.clone(),
            borrow(0, 0, 0),
            stage,
            borrow(1, 1, 2),
            borrow(2, 0, 0),
        ];
        let q = ViewPlan { ops: &stale, ..q };
        assert!(runtime_index_roles(&q, &indices).is_err());
    }
}

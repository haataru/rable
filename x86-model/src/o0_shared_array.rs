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
    if !(1..=256).contains(&p.frame_words)
        || p.original_root >= 2
        || p.original_helper >= 2
        || p.original_root == p.original_helper
        || !(1..=256).contains(&p.helper_len)
        || p.helper_index >= p.helper_len
        || p.ops.len() > 16_384
        || fuel > 100_000
        || !(193 + 16..=1024 * 1024).contains(&bytes.len())
        || p.helper_offset.checked_add(193 + 16) != Some(bytes.len())
    {
        return err("fixed shared plan bounds");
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
    for op in &p.ops {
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
                let mut read = [0x48, 0x8b, 0x87, 0, 0, 0, 0];
                read[3..].copy_from_slice(&((p.helper_index * 8) as i32).to_le_bytes());
                let i = w.cpu.image.instr(w.cpu.ip)?;
                if w.cpu.addr(&i)? != pointer + (p.helper_index * 8) as u64 {
                    return err("fixed shared actual relative read address differs");
                }
                w.one(&read)?;
                let value = w.cpu.reg(R::RAX)?;
                if value != words[p.helper_index] {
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
                    index: p.helper_index,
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

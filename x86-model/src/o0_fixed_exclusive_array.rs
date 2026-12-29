//! Exact private single fixed-exclusive-array mutation observer.
//! Shared watch geometry is reused, never shared no-write policy.
use super::o0_shared_array::{Watch, disp, frame_word, slot_addr, snapshot};
use super::{Cpu, ElfObservation, Flags, Image, R, Reg, STACK_TOP, err};
use std::collections::{BTreeMap, BTreeSet};

const BASE: u64 = 0x400000 + 176;
const BODY: u64 = BASE + 17;
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FixedExclusiveArrayOp {
    Immediate {
        slot: usize,
        word: u64,
    },
    Move {
        from: usize,
        to: usize,
    },
    OwnerRead {
        statement: usize,
        owner: usize,
        first: usize,
        len: usize,
        index: usize,
        dest: usize,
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
pub struct FixedExclusiveArrayPlan {
    pub frame_words: usize,
    pub original_root: usize,
    pub original_helper: usize,
    pub helper_offset: usize,
    pub helper_len: usize,
    pub helper_index: usize,
    pub helper_write_index: usize,
    pub helper_write_word: u64,
    pub ops: Vec<FixedExclusiveArrayOp>,
    pub result_slot: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FixedExclusiveEvent {
    Mutation {
        statement: usize,
        owner: usize,
        before: Vec<u64>,
        after: Vec<u64>,
        read_index: usize,
        write_index: usize,
        result: u64,
    },
    OwnerRead {
        statement: usize,
        owner: usize,
        words: Vec<u64>,
        index: usize,
        result: u64,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FixedExclusiveArrayObservation {
    pub elf: ElfObservation,
    pub events: Vec<FixedExclusiveEvent>,
}
#[doc(hidden)]
pub fn model_closed_o0_fixed_exclusive_array(
    bytes: &[u8],
    fuel: u64,
    p: &FixedExclusiveArrayPlan,
) -> Result<FixedExclusiveArrayObservation, String> {
    if !(1..=256).contains(&p.frame_words)
        || p.original_root >= 2
        || p.original_helper >= 2
        || p.original_root == p.original_helper
        || !(1..=64).contains(&p.helper_len)
        || p.helper_index >= p.helper_len
        || p.helper_write_index >= p.helper_len
        || p.ops.len() > 16_384
        || fuel > 100_000
        || !(193 + 33..=1024 * 1024).contains(&bytes.len())
        || p.helper_offset.checked_add(193 + 33) != Some(bytes.len())
    {
        return err("fixed exclusive plan bounds");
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
        return err("fixed exclusive exact ELF envelope");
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
        return err("fixed exclusive root entry");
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
        return err("fixed exclusive root frame alignment");
    }
    let mut init = BTreeSet::new();
    let mut events = vec![];
    let mut calls = 0usize;
    let mut sites = BTreeSet::new();
    let mut last_site = None;
    let helper = BODY + p.helper_offset as u64;
    for op in &p.ops {
        if w.cpu.ip >= helper || w.cpu.reg(R::RBP)? != base || w.cpu.reg(R::RSP)? != sp {
            return err("fixed exclusive active root geometry");
        }
        match *op {
            FixedExclusiveArrayOp::Immediate { slot, word } => {
                let mut m = [0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0];
                m[2..].copy_from_slice(&word.to_le_bytes());
                w.one(&m)?;
                w.store(slot, p.frame_words)?;
                if frame_word(&w.cpu, base, slot)? != word {
                    return err("fixed exclusive immediate store");
                }
                init.insert(slot);
            }
            FixedExclusiveArrayOp::Move { from, to } => {
                if !init.contains(&from) {
                    return err("fixed exclusive uninitialized source");
                }
                let value = frame_word(&w.cpu, base, from)?;
                w.load(from, p.frame_words)?;
                w.store(to, p.frame_words)?;
                if frame_word(&w.cpu, base, to)? != value {
                    return err("fixed exclusive moved word differs");
                }
                init.insert(to);
            }
            FixedExclusiveArrayOp::OwnerRead {
                statement,
                owner,
                first,
                len,
                index,
                dest,
            } => {
                let end = first
                    .checked_add(len)
                    .filter(|&n| n <= p.frame_words)
                    .ok_or("exclusive owner read extent")?;
                if !(1..=64).contains(&len)
                    || index >= len
                    || !sites.insert(statement)
                    || last_site.is_some_and(|x| x >= statement)
                    || (first..end).contains(&dest)
                    || (first..end).any(|s| !init.contains(&s))
                {
                    return err("exclusive root owner read role");
                }
                last_site = Some(statement);
                let words = (first..end)
                    .rev()
                    .map(|s| frame_word(&w.cpu, base, s))
                    .collect::<Result<Vec<_>, _>>()?;
                w.load(end - 1 - index, p.frame_words)?;
                let result = w.cpu.reg(R::RAX)?;
                w.store(dest, p.frame_words)?;
                if result != words[index] || frame_word(&w.cpu, base, dest)? != result {
                    return err("exclusive root owner read result");
                }
                init.insert(dest);
                events.push(FixedExclusiveEvent::OwnerRead {
                    statement,
                    owner,
                    words,
                    index,
                    result,
                });
            }
            FixedExclusiveArrayOp::Borrow {
                statement,
                owner,
                first,
                len,
                dest,
            } => {
                let end = first
                    .checked_add(len)
                    .filter(|&n| n <= p.frame_words)
                    .ok_or("fixed exclusive owner extent")?;
                if len != p.helper_len
                    || !sites.insert(statement)
                    || last_site.is_some_and(|x| x >= statement)
                    || (first..end).contains(&dest)
                    || (first..end).any(|s| !init.contains(&s))
                {
                    return err("fixed exclusive owner/source call role differs");
                }
                last_site = Some(statement);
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
                    return err("fixed exclusive ascending owner pointer differs");
                }
                let resume = w.cpu.ip + 5;
                let delta = i32::try_from(helper as i64 - resume as i64)
                    .map_err(|_| "fixed exclusive relocation")?;
                let mut call = [0xe8, 0, 0, 0, 0];
                call[1..].copy_from_slice(&delta.to_le_bytes());
                w.one(&call)?;
                if w.cpu.ip != helper
                    || w.cpu.reg(R::RSP)? != sp - 8
                    || w.cpu.mem(sp - 8, 8)? != resume
                {
                    return err("fixed exclusive actual direct call differs");
                }
                w.one(&[0x55])?;
                w.one(&[0x48, 0x89, 0xe5])?;
                if w.cpu.reg(R::RBP)? != sp - 16 || w.cpu.reg(R::RDI)? != pointer {
                    return err("fixed exclusive helper home geometry");
                }
                let mut read = [0x48, 0x8b, 0x87, 0, 0, 0, 0];
                read[3..].copy_from_slice(&((p.helper_index * 8) as i32).to_le_bytes());
                let i = w.cpu.image.instr(w.cpu.ip)?;
                if w.cpu.addr(&i)? != pointer + (p.helper_index * 8) as u64 {
                    return err("fixed exclusive actual relative read address differs");
                }
                w.one(&read)?;
                let value = w.cpu.reg(R::RAX)?;
                if value != words[p.helper_index] {
                    return err("fixed exclusive actual borrowed cell differs");
                }
                // RAX retains the original old scalar. RCX carries only the
                // independently source-bound RHS word; exactly one addressed
                // eight-byte write is permitted.
                let mut rhs = [0x48, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0];
                rhs[2..].copy_from_slice(&p.helper_write_word.to_le_bytes());
                w.one(&rhs)?;
                let mut store = [0x48, 0x89, 0x8f, 0, 0, 0, 0];
                store[3..].copy_from_slice(&((p.helper_write_index * 8) as i32).to_le_bytes());
                let write_addr = pointer + (p.helper_write_index * 8) as u64;
                let decoded = w.cpu.image.instr(w.cpu.ip)?;
                if w.cpu.addr(&decoded)? != write_addr || w.cpu.reg(R::RCX)? != p.helper_write_word
                {
                    return err("fixed exclusive actual relative store address or source differs");
                }
                w.one(&store)?;
                let mut expected = before;
                let offset = usize::try_from(
                    write_addr
                        .checked_sub(sp)
                        .ok_or("exclusive store below owner frame")?,
                )
                .map_err(|_| "exclusive store frame offset")?;
                let window = expected
                    .get_mut(offset..offset + 8)
                    .ok_or("exclusive store outside owner frame")?;
                for (byte, new) in window.iter_mut().zip(p.helper_write_word.to_le_bytes()) {
                    *byte = Some(new);
                }
                // Compare at the exact store boundary, not just at return.
                if w.cpu.reg(R::RAX)? != value || snapshot(&w.cpu, sp, STACK_TOP)? != expected {
                    return err("fixed exclusive modified unauthorized caller cell");
                }
                let after = (first..end)
                    .rev()
                    .map(|s| frame_word(&w.cpu, base, s))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut expected_owner = words.clone();
                expected_owner[p.helper_write_index] = p.helper_write_word;
                if after != expected_owner || w.cpu.ip + 5 != 0x400000 + bytes.len() as u64 {
                    return err("fixed exclusive exact owner post-state or helper extent");
                }
                w.epilogue()?;
                if w.cpu.ip != resume
                    || w.cpu.reg(R::RSP)? != sp
                    || w.cpu.reg(R::RBP)? != base
                    || w.cpu.reg(R::RAX)? != value
                    || snapshot(&w.cpu, sp, STACK_TOP)? != expected
                {
                    return err("fixed exclusive callee modified peer or return");
                }
                for (reg, word) in preserved {
                    if w.cpu.reg(reg)? != word {
                        return err("fixed exclusive preserved register differs");
                    }
                }
                w.store(dest, p.frame_words)?;
                if frame_word(&w.cpu, base, dest)? != value {
                    return err("fixed exclusive return destination differs");
                }
                init.insert(dest);
                calls += 1;
                events.push(FixedExclusiveEvent::Mutation {
                    statement,
                    owner,
                    before: words,
                    after,
                    read_index: p.helper_index,
                    write_index: p.helper_write_index,
                    result: value,
                });
            }
        }
        if w.cpu.ip >= helper {
            return err("fixed exclusive root action crossed helper");
        }
    }
    if calls == 0 || !init.contains(&p.result_slot) {
        return err("fixed exclusive missing source call/result");
    }
    let expected = frame_word(&w.cpu, base, p.result_slot)?;
    w.load(p.result_slot, p.frame_words)?;
    if w.cpu.ip + 5 != helper {
        return err("fixed exclusive root body extent");
    }
    w.epilogue()?;
    if w.cpu.ip != BASE + 5
        || w.cpu.reg(R::RSP)? != STACK_TOP
        || w.cpu.reg(R::RBP)? != 0
        || w.cpu.reg(R::RAX)? != expected
    {
        return err("fixed exclusive root return differs");
    }
    for (reg, word) in preserved {
        if w.cpu.reg(reg)? != word {
            return err("fixed exclusive root preserved register differs");
        }
    }
    w.one(&[0x48, 0x89, 0xc7])?;
    w.one(&[0xb8, 60, 0, 0, 0])?;
    let exit = w
        .exact(&[0x0f, 0x05])?
        .ok_or("fixed exclusive missing exit")?;
    if exit != expected {
        return err("fixed exclusive full exit differs");
    }
    Ok(FixedExclusiveArrayObservation {
        elf: ElfObservation {
            exit: exit as u8,
            exit_arg: exit,
            instructions: w.steps,
        },
        events,
    })
}

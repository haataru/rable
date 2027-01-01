//! First exact full-owner dynamic shared slice. This separate data model
//! retains pointer+length chronology with a guarded constant relative read
//! (or length result); full-owner entry still forbids windows. Separate
//! strict bounded partial entry independently decodes its offset/length.
use super::o0_shared_array::{Watch, disp, frame_word, slot_addr, snapshot};
use super::{Cpu, ElfObservation, Flags, Image, R, Reg, STACK_TOP, err};
use std::collections::{BTreeMap, BTreeSet};
const BASE: u64 = 0x400000 + 176;
const BODY: u64 = BASE + 17;
const CAP: usize = 64;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SharedSliceLeaf {
    Length,
    Index(usize),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SharedSliceOp {
    Immediate {
        slot: usize,
        word: u64,
    },
    Move {
        from: usize,
        to: usize,
    },
    RangeLength {
        hi: usize,
        lo: usize,
        to: usize,
    },
    Borrow {
        statement: usize,
        owner: usize,
        first: usize,
        owner_len: usize,
        start: usize,
        length: usize,
        dest: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SharedSlicePlan {
    pub frame_words: usize,
    pub original_root: usize,
    pub original_helper: usize,
    pub helper_offset: usize,
    pub leaf: SharedSliceLeaf,
    pub ops: Vec<SharedSliceOp>,
    pub result_slot: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SharedSliceRead {
    pub statement: usize,
    pub owner: usize,
    pub owner_words: Vec<u64>,
    pub start: u64,
    pub length: u64,
    pub index: Option<usize>,
    pub result: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SharedSliceObservation {
    pub elf: ElfObservation,
    pub reads: Vec<SharedSliceRead>,
}
fn imm(w: &mut Watch<'_>, reg: u8, word: u64) -> Result<(), String> {
    let mut b = [0x48, 0xb8 + reg, 0, 0, 0, 0, 0, 0, 0, 0];
    b[2..].copy_from_slice(&word.to_le_bytes());
    w.one(&b)
}
fn load_to(w: &mut Watch<'_>, reg: u8, slot: usize, words: usize) -> Result<(), String> {
    let mut b = [0x48, 0x8b, 0x85 + (reg << 3), 0, 0, 0, 0];
    b[3..].copy_from_slice(&disp(slot, words)?);
    w.one(&b)
}
fn guard(w: &mut Watch<'_>, condition: u8, trap: u64) -> Result<(), String> {
    let resume = w.cpu.ip.checked_add(6).ok_or("slice branch extent")?;
    let displacement =
        i32::try_from(trap as i64 - resume as i64).map_err(|_| "slice guard displacement")?;
    let mut b = [0x0f, condition, 0, 0, 0, 0];
    b[2..].copy_from_slice(&displacement.to_le_bytes());
    w.one(&b)?;
    if w.cpu.ip != resume {
        return err("shared slice actual guard rejected source");
    }
    Ok(())
}
#[doc(hidden)]
pub fn model_closed_o0_shared_slice_elf(
    bytes: &[u8],
    fuel: u64,
    p: &SharedSlicePlan,
) -> Result<SharedSliceObservation, String> {
    model_view(bytes, fuel, p, false)
}
/// Separate bounded original partial-view evidence. The same private
/// caller/leaf layout is required, with exact additional offset guards and
/// a physically decoded pointer computed from the captured runtime start.
#[doc(hidden)]
pub fn model_closed_o0_partial_shared_slice_elf(
    bytes: &[u8],
    fuel: u64,
    p: &SharedSlicePlan,
) -> Result<SharedSliceObservation, String> {
    model_view(bytes, fuel, p, true)
}
fn partial_owner_regions(p: &SharedSlicePlan) -> Result<(), String> {
    let mut owners = BTreeMap::<usize, (usize, usize)>::new();
    for op in &p.ops {
        let SharedSliceOp::Borrow {
            owner,
            first,
            owner_len,
            ..
        } = *op
        else {
            continue;
        };
        let end = first
            .checked_add(owner_len)
            .filter(|&n| n <= p.frame_words)
            .ok_or("partial view owner extent")?;
        if !(2..=CAP).contains(&owner_len) {
            return err("partial view owner extent");
        }
        if let Some(region) = owners.get(&owner) {
            if *region != (first, end) {
                return err("partial view logical owner region changed");
            }
        } else {
            if owners.values().any(|&(from, to)| first < to && from < end) {
                return err("partial view distinct owner regions overlap");
            }
            owners.insert(owner, (first, end));
        }
    }
    for op in &p.ops {
        if let SharedSliceOp::Borrow {
            start,
            length,
            dest,
            ..
        } = *op
        {
            if [start, length, dest].iter().any(|&slot| {
                slot >= p.frame_words
                    || owners
                        .values()
                        .any(|&(from, to)| (from..to).contains(&slot))
            }) {
                return err("partial view scalar capture or result aliases an owner");
            }
        }
    }
    Ok(())
}
fn strict_partial(lo: u64, len: u64, extent: usize) -> Result<(usize, usize), String> {
    let n = extent as u64;
    let hi = lo
        .checked_add(len)
        .filter(|&hi| hi <= n)
        .ok_or("partial view end exceeds backing")?;
    if len == 0 || len >= n {
        return err("partial view must be nonempty and strict");
    }
    Ok((
        usize::try_from(lo).map_err(|_| "partial view start")?,
        usize::try_from(hi).map_err(|_| "partial view end")?,
    ))
}
fn model_view(
    bytes: &[u8],
    fuel: u64,
    p: &SharedSlicePlan,
    partial: bool,
) -> Result<SharedSliceObservation, String> {
    if !(1..=256).contains(&p.frame_words)
        || p.original_root >= 2
        || p.original_helper >= 2
        || p.original_root == p.original_helper
        || matches!(p.leaf,SharedSliceLeaf::Index(i) if i>=CAP)
        || p.ops.len() > 16_384
        || fuel > 100_000
        || !(193 + 2..=1024 * 1024).contains(&bytes.len())
        || p.helper_offset < 2
        || p.helper_offset >= bytes.len() - 193
    {
        return err("shared slice bounded source catalog");
    }
    if partial {
        partial_owner_regions(p)?;
    }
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
    let helper = BODY + p.helper_offset as u64;
    let root_trap = helper - 2;
    let leaf_trap = 0x400000 + bytes.len() as u64 - 2;
    if bytes[..176] != h
        || bytes[176..193]
            != [
                0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
            ]
        || bytes.get(193 + p.helper_offset - 2..193 + p.helper_offset) != Some(&[0x0f, 0x0b])
        || !bytes.ends_with(&[0x0f, 0x0b])
    {
        return err("shared slice exact image and trap envelope");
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
    let preserved = [
        (R::RBX, 0x1234_5678_9abc_def0),
        (R::R12, 0x0fed_cba9_8765_4321),
        (R::R13, 0x1357_9bdf_2468_ace0),
        (R::R14, 0xface_b00c_dead_beef),
        (R::R15, 0x0123_4567_7654_3210),
    ];
    for (r, v) in preserved {
        w.cpu.setreg(r, v)?;
    }
    w.one(&[0xe8, 12, 0, 0, 0])?;
    if w.cpu.ip != BODY || w.cpu.reg(R::RSP)? != STACK_TOP - 8 {
        return err("shared slice root entry");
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
        return err("shared slice root frame");
    }
    let mut init = BTreeSet::new();
    let mut sites = BTreeSet::new();
    let mut reads = vec![];
    for op in &p.ops {
        if w.cpu.ip >= root_trap || w.cpu.reg(R::RBP)? != base || w.cpu.reg(R::RSP)? != sp {
            return err("shared slice active root geometry");
        }
        match *op {
            SharedSliceOp::Immediate { slot, word } => {
                imm(&mut w, 0, word)?;
                w.store(slot, p.frame_words)?;
                if frame_word(&w.cpu, base, slot)? != word {
                    return err("shared slice literal store");
                }
                init.insert(slot);
            }
            SharedSliceOp::Move { from, to } => {
                if !init.contains(&from) {
                    return err("shared slice unknown source word");
                }
                let v = frame_word(&w.cpu, base, from)?;
                w.load(from, p.frame_words)?;
                w.store(to, p.frame_words)?;
                if frame_word(&w.cpu, base, to)? != v {
                    return err("shared slice move differs");
                }
                init.insert(to);
            }
            SharedSliceOp::RangeLength { hi, lo, to } => {
                if !init.contains(&hi) || !init.contains(&lo) {
                    return err("shared slice range source uninitialized");
                }
                let expected = frame_word(&w.cpu, base, hi)?
                    .checked_sub(frame_word(&w.cpu, base, lo)?)
                    .ok_or("shared slice original range underflow")?;
                w.load(hi, p.frame_words)?;
                load_to(&mut w, 1, lo, p.frame_words)?;
                w.one(&[0x48, 0x29, 0xc8])?;
                guard(&mut w, 0x82, root_trap)?;
                w.store(to, p.frame_words)?;
                if frame_word(&w.cpu, base, to)? != expected {
                    return err("shared slice actual length subtraction differs");
                }
                init.insert(to);
            }
            SharedSliceOp::Borrow {
                statement,
                owner,
                first,
                owner_len,
                start,
                length,
                dest,
            } => {
                let end = first
                    .checked_add(owner_len)
                    .filter(|&n| n <= p.frame_words)
                    .ok_or("shared slice owner extent")?;
                if !(1..=CAP).contains(&owner_len)
                    || !sites.insert(statement)
                    || start == length
                    || (first..end).contains(&start)
                    || (first..end).contains(&length)
                    || (first..end).contains(&dest)
                    || !init.contains(&start)
                    || !init.contains(&length)
                    || (first..end).any(|s| !init.contains(&s))
                {
                    return err("shared slice distinct complete owner/range role");
                }
                let lo = frame_word(&w.cpu, base, start)?;
                let len = frame_word(&w.cpu, base, length)?;
                let (view_start, view_end) = if partial {
                    strict_partial(lo, len, owner_len)?
                } else {
                    if lo != 0 || len != owner_len as u64 {
                        return err("shared slice direct full-owner source extent differs");
                    }
                    (0, owner_len)
                };
                let cells = (first..end)
                    .rev()
                    .map(|s| frame_word(&w.cpu, base, s))
                    .collect::<Result<Vec<_>, _>>()?;
                let snapshot_before = snapshot(&w.cpu, sp, STACK_TOP)?;
                let backing = slot_addr(base, end - 1)?;
                // Independently computed address must lie within the complete
                // original owner; every observed peer remains unchanged.
                let ptr = backing
                    .checked_add((view_start * 8) as u64)
                    .ok_or("partial view physical start overflow")?;
                let limit = backing
                    .checked_add((view_end * 8) as u64)
                    .ok_or("partial view physical end overflow")?;
                if limit
                    > backing
                        .checked_add((owner_len * 8) as u64)
                        .ok_or("owner physical extent overflow")?
                    || ptr >= limit
                {
                    return err("shared slice physical view extent");
                }
                let mut lea = [0x48, 0x8d, 0xbd, 0, 0, 0, 0];
                lea[3..].copy_from_slice(&disp(end - 1, p.frame_words)?);
                w.load(start, p.frame_words)?;
                if partial {
                    imm(&mut w, 1, owner_len as u64)?;
                    w.one(&[0x48, 0x39, 0xc8])?;
                    guard(&mut w, 0x83, root_trap)?;
                    w.one(&[0x48, 0x29, 0xc1])?;
                    if w.cpu.reg(R::RCX)? != owner_len as u64 - lo {
                        return err("partial owner remainder differs");
                    }
                    w.load(length, p.frame_words)?;
                    w.one(&[0x48, 0x85, 0xc0])?;
                    guard(&mut w, 0x84, root_trap)?;
                    w.one(&[0x48, 0x39, 0xc8])?;
                    guard(&mut w, 0x87, root_trap)?;
                    imm(&mut w, 1, owner_len as u64)?;
                    w.one(&[0x48, 0x39, 0xc8])?;
                    guard(&mut w, 0x83, root_trap)?;
                    w.one(&[0x48, 0x89, 0xc6])?;
                    w.load(start, p.frame_words)?;
                    w.one(&lea)?;
                    if w.cpu.reg(R::RDI)? != backing {
                        return err("partial owner actual base differs");
                    }
                    let ins = w.cpu.image.instr(w.cpu.ip)?;
                    if w.cpu.addr(&ins)? != ptr {
                        return err("partial actual indexed pointer offset differs");
                    }
                    w.one(&[0x48, 0x8d, 0x3c, 0xc7])?;
                } else {
                    w.one(&[0x48, 0x85, 0xc0])?;
                    guard(&mut w, 0x85, root_trap)?;
                    w.load(length, p.frame_words)?;
                    imm(&mut w, 1, owner_len as u64)?;
                    w.one(&[0x48, 0x39, 0xc8])?;
                    guard(&mut w, 0x85, root_trap)?;
                    w.one(&lea)?;
                    load_to(&mut w, 6, length, p.frame_words)?;
                }
                if w.cpu.reg(R::RDI)? != ptr || w.cpu.reg(R::RSI)? != len {
                    return err("shared slice actual ordered pointer/length pair");
                }
                let resume = w.cpu.ip + 5;
                let delta = i32::try_from(helper as i64 - resume as i64)
                    .map_err(|_| "shared slice local call displacement")?;
                let mut call = [0xe8, 0, 0, 0, 0];
                call[1..].copy_from_slice(&delta.to_le_bytes());
                w.one(&call)?;
                if w.cpu.ip != helper
                    || w.cpu.reg(R::RSP)? != sp - 8
                    || w.cpu.mem(sp - 8, 8)? != resume
                {
                    return err("shared slice helper call/return PC differs");
                }
                w.one(&[0x55])?;
                w.one(&[0x48, 0x89, 0xe5])?;
                if w.cpu.reg(R::RBP)? != sp - 16
                    || w.cpu.reg(R::RDI)? != ptr
                    || w.cpu.reg(R::RSI)? != len
                {
                    return err("shared slice formal geometry");
                }
                w.one(&[0x48, 0x89, 0xf1])?;
                imm(&mut w, 0, CAP as u64)?;
                w.one(&[0x48, 0x39, 0xc8])?;
                guard(&mut w, 0x82, leaf_trap)?;
                let (index, expected) = match p.leaf {
                    SharedSliceLeaf::Length => {
                        w.one(&[0x48, 0x89, 0xf0])?;
                        (None, len)
                    }
                    SharedSliceLeaf::Index(i) => {
                        if i >= view_end - view_start {
                            return err("shared slice relative logical bound");
                        }
                        w.one(&[0x48, 0x89, 0xf1])?;
                        imm(&mut w, 0, i as u64)?;
                        w.one(&[0x48, 0x39, 0xc8])?;
                        guard(&mut w, 0x83, leaf_trap)?;
                        let mut read = [0x48, 0x8b, 0x87, 0, 0, 0, 0];
                        read[3..].copy_from_slice(&((i * 8) as i32).to_le_bytes());
                        let ins = w.cpu.image.instr(w.cpu.ip)?;
                        let address = ptr
                            .checked_add((i * 8) as u64)
                            .ok_or("slice indexed address overflow")?;
                        if address.checked_add(8).is_none_or(|end| end > limit)
                            || w.cpu.addr(&ins)? != address
                        {
                            return err("shared slice actual indexed address differs");
                        }
                        w.one(&read)?;
                        (Some(i), cells[view_start + i])
                    }
                };
                if w.cpu.reg(R::RAX)? != expected || w.cpu.ip + 5 != leaf_trap {
                    return err("shared slice actual leaf value/extent");
                }
                w.epilogue()?;
                if w.cpu.ip != resume
                    || w.cpu.reg(R::RSP)? != sp
                    || w.cpu.reg(R::RBP)? != base
                    || snapshot(&w.cpu, sp, STACK_TOP)? != snapshot_before
                {
                    return err("shared slice changed caller/owner or return geometry");
                }
                for (r, v) in preserved {
                    if w.cpu.reg(r)? != v {
                        return err("shared slice preserved register differs");
                    }
                }
                w.store(dest, p.frame_words)?;
                if frame_word(&w.cpu, base, dest)? != expected {
                    return err("shared slice result destination differs");
                }
                init.insert(dest);
                reads.push(SharedSliceRead {
                    statement,
                    owner,
                    owner_words: cells,
                    start: lo,
                    length: len,
                    index,
                    result: expected,
                });
            }
        }
        if w.cpu.ip >= root_trap {
            return err("shared slice root action crossed trap/helper");
        }
    }
    if reads.is_empty() || !init.contains(&p.result_slot) {
        return err("shared slice missing original call/result");
    }
    let expected = frame_word(&w.cpu, base, p.result_slot)?;
    w.load(p.result_slot, p.frame_words)?;
    if w.cpu.ip + 5 != root_trap {
        return err("shared slice exact root body extent");
    }
    w.epilogue()?;
    if w.cpu.ip != BASE + 5
        || w.cpu.reg(R::RSP)? != STACK_TOP
        || w.cpu.reg(R::RBP)? != 0
        || w.cpu.reg(R::RAX)? != expected
    {
        return err("shared slice full root return");
    }
    for (r, v) in preserved {
        if w.cpu.reg(r)? != v {
            return err("shared slice root preserved register");
        }
    }
    w.one(&[0x48, 0x89, 0xc7])?;
    w.one(&[0xb8, 60, 0, 0, 0])?;
    let exit = w.exact(&[0x0f, 0x05])?.ok_or("shared slice missing exit")?;
    if exit != expected {
        return err("shared slice full result differs");
    }
    Ok(SharedSliceObservation {
        elf: ElfObservation {
            exit: exit as u8,
            exit_arg: exit,
            instructions: w.steps,
        },
        reads,
    })
}

#[cfg(test)]
mod partial_tests {
    use super::*;
    #[test]
    fn exact_partial_view_bounds_and_owner_catalog_refuse_overflow_full_empty_peer_alias() {
        assert_eq!(strict_partial(1, 2, 4), Ok((1, 3)));
        assert_eq!(strict_partial(0, 3, 4), Ok((0, 3)));
        assert_eq!(strict_partial(3, 1, 4), Ok((3, 4)));
        for (lo, len, n) in [
            (0, 4, 4),
            (2, 0, 4),
            (3, 2, 4),
            (u64::MAX, 1, 4),
            (1, u64::MAX, 4),
        ] {
            assert!(strict_partial(lo, len, n).is_err());
        }
        let borrow = |statement, owner, first| SharedSliceOp::Borrow {
            statement,
            owner,
            first,
            owner_len: 2,
            start: 4,
            length: 5,
            dest: 6,
        };
        let p = SharedSlicePlan {
            frame_words: 8,
            original_root: 0,
            original_helper: 1,
            helper_offset: 32,
            leaf: SharedSliceLeaf::Length,
            ops: vec![borrow(0, 0, 0), borrow(1, 1, 2), borrow(2, 0, 0)],
            result_slot: 6,
        };
        partial_owner_regions(&p).unwrap();
        let mut bad = p.clone();
        bad.ops[2] = borrow(2, 0, 2);
        assert!(partial_owner_regions(&bad).is_err());
        let mut bad = p.clone();
        bad.ops[1] = borrow(1, 1, 1);
        assert!(partial_owner_regions(&bad).is_err());
        let mut bad = p.clone();
        let SharedSliceOp::Borrow { dest, .. } = &mut bad.ops[0] else {
            panic!()
        };
        *dest = 3;
        assert!(partial_owner_regions(&bad).is_err());
    }
}

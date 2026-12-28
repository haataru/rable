//! The emitted ELF is treated solely as bytes. Independent format reader and
//! whitelist decoder model its arithmetic, without executing a host child.
use rable_mir::{RawModuleUnit, resolve_project_modules};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::parse_project_module;

const ROOT: &str = r#"
mod mini_elf;
use crate::mini_elf::ImageWord;
use crate::mini_elf::emit_word;
use crate::mini_elf::pack;
#[verified] #[total]
fn run(code:[u64;4],used:u64,index:u64)->ImageWord {
    return emit_word(code,used,index);
}
#[verified] #[total] fn pack_case(words:[u16;16])->[u64;4] {return pack(words); }
"#;

fn mir() -> rable_mir::Program {
    let units = [
        ("", ROOT),
        ("mini_elf", include_str!("../../../library/mini_elf.rb")),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, (name, source))| RawModuleUnit {
        path: if name.is_empty() {
            vec![]
        } else {
            vec![name.into()]
        },
        file: parse_project_module(source).unwrap_or_else(|e| panic!("{name}: {e:?}")),
        offset: i * 100_000,
    })
    .collect();
    rable_mir::lower(&resolve_project_modules(units).unwrap()).unwrap()
}

fn words(code: &[(u8, u8)], pad: u8) -> Value {
    assert!(code.len() <= 16);
    let mut bytes = [pad; 32];
    for (i, &(op, arg)) in code.iter().enumerate() {
        bytes[2 * i] = op;
        bytes[2 * i + 1] = arg;
    }
    Value::Array(
        bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|p| Value::U64(u64::from_le_bytes(*p)))
            .collect(),
    )
}

fn observe(p: &rable_mir::Program, code: &Value, used: u64, index: u64) -> (u64, u64, u8) {
    let result = execute(
        p,
        "run",
        &[code.clone(), Value::U64(used), Value::U64(index)],
        1_000_000,
    );
    let Outcome::Returned(Value::Record { fields, .. }) = result else {
        panic!("{result:?}")
    };
    let [Value::U64(bits), Value::U64(total), Value::U8(error)] = fields.as_slice() else {
        panic!("{fields:?}")
    };
    (*bits, *total, *error)
}

fn image(p: &rable_mir::Program, code: &[(u8, u8)], pad: u8) -> Vec<u8> {
    let packed = words(code, pad);
    let used = 2 * code.len() as u64;
    let (_, total, error) = observe(p, &packed, used, 0);
    assert_eq!(error, 0);
    assert_eq!(total, 184 + 8 * code.len() as u64);
    let mut out = Vec::new();
    for index in 0..total / 8 {
        let (bits, n, error) = observe(p, &packed, used, index);
        assert_eq!((n, error), (total, 0));
        out.extend(bits.to_le_bytes());
    }
    for i in [total / 8, 39, u64::MAX] {
        assert_eq!(observe(p, &packed, used, i), (0, total, 0));
    }
    out
}

fn reference(code: &[(u8, u8)]) -> u64 {
    let mut stack = Vec::<u64>::new();
    let mut locals = [None; 4];
    for &(op, arg) in code {
        match op {
            1 => stack.push(arg.into()),
            2 => stack.push(locals[usize::from(arg)].unwrap()),
            3..=5 => {
                let rhs = stack.pop().unwrap();
                let lhs = stack.pop().unwrap();
                stack.push(match op {
                    3 => lhs.wrapping_add(rhs),
                    4 => lhs.wrapping_sub(rhs),
                    5 => lhs.wrapping_mul(rhs),
                    _ => unreachable!(),
                });
            }
            6 => {
                assert_eq!(stack.len(), 1);
                assert!(
                    locals[usize::from(arg)]
                        .replace(stack.pop().unwrap())
                        .is_none()
                );
            }
            7 => {
                assert_eq!(stack.len(), 1);
                return stack.pop().unwrap();
            }
            _ => panic!("bad reference opcode"),
        }
    }
    panic!("no halt");
}

fn u16_at(b: &[u8], i: usize) -> u16 {
    u16::from_le_bytes(b[i..i + 2].try_into().unwrap())
}
fn u32_at(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap())
}
fn u64_at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}

/// Independent field-oriented ELF parser; no section table or executable stack.
fn text(b: &[u8]) -> &[u8] {
    assert!((200..=312).contains(&b.len()) && b.len().is_multiple_of(8));
    assert_eq!(
        &b[..16],
        &[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    );
    assert_eq!((u16_at(b, 16), u16_at(b, 18), u32_at(b, 20)), (2, 62, 1));
    assert_eq!(u64_at(b, 24), 0x400000 + 176);
    assert_eq!(u64_at(b, 32), 64);
    assert_eq!(u64_at(b, 40), 0);
    assert_eq!(u32_at(b, 48), 0);
    assert_eq!((u16_at(b, 52), u16_at(b, 54), u16_at(b, 56)), (64, 56, 2));
    assert_eq!((u16_at(b, 58), u16_at(b, 60), u16_at(b, 62)), (0, 0, 0));
    let ph = &b[64..120];
    assert_eq!((u32_at(ph, 0), u32_at(ph, 4)), (1, 5));
    assert_eq!(
        (u64_at(ph, 8), u64_at(ph, 16), u64_at(ph, 24)),
        (0, 0x400000, 0x400000)
    );
    assert_eq!(
        (u64_at(ph, 32), u64_at(ph, 40), u64_at(ph, 48)),
        (b.len() as u64, b.len() as u64, 4096)
    );
    let stack = &b[120..176];
    assert_eq!((u32_at(stack, 0), u32_at(stack, 4)), (0x6474e551, 6));
    assert!(stack[8..48].iter().all(|&x| x == 0));
    assert_eq!(u64_at(stack, 48), 16);
    &b[176..]
}

/// Decode the exact machine instruction stream instead of running emitted
/// bytes. Simulate addresses and operand-stack bounds independently of Rable.
fn decode(code: &[u8]) -> (u64, Vec<(u8, u8)>) {
    assert_eq!(
        &code[..8],
        &[0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0xe5, 0x90]
    );
    let initial_rsp = 0x10000u64;
    let rbp = initial_rsp - 32;
    let mut rsp = rbp;
    let mut memory = std::collections::BTreeMap::<u64, u64>::new();
    let mut decoded = Vec::new();
    fn push(m: &mut std::collections::BTreeMap<u64, u64>, sp: &mut u64, bp: u64, v: u64) {
        *sp -= 8;
        assert!(*sp >= bp - 128 && *sp < bp);
        assert!(m.insert(*sp, v).is_none());
    }
    fn pop(m: &mut std::collections::BTreeMap<u64, u64>, sp: &mut u64, bp: u64) -> u64 {
        assert!(*sp < bp);
        let v = m.remove(sp).unwrap();
        *sp += 8;
        v
    }
    let rest = &code[8..];
    let count = rest.len() / 8;
    for (i, b) in rest.as_chunks::<8>().0.iter().enumerate() {
        match b {
            [0x68, arg, 0, 0, 0, 0x90, 0x90, 0x90] => {
                decoded.push((1, *arg));
                push(&mut memory, &mut rsp, rbp, u64::from(*arg));
            }
            [0xff, 0x75, disp, 0x90, 0x90, 0x90, 0x90, 0x90] => {
                assert!(*disp <= 24 && disp % 8 == 0);
                decoded.push((2, disp / 8));
                let v = memory[&(rbp + u64::from(*disp))];
                push(&mut memory, &mut rsp, rbp, v);
            }
            [0x58, 0x48, 0x89, 0x45, disp, 0x90, 0x90, 0x90] => {
                assert!(*disp <= 24 && disp % 8 == 0);
                decoded.push((6, disp / 8));
                let v = pop(&mut memory, &mut rsp, rbp);
                assert_eq!(rsp, rbp);
                assert!(memory.insert(rbp + u64::from(*disp), v).is_none());
            }
            [0x59, 0x58, 0x48, 0x01, 0xc8, 0x50, 0x90, 0x90]
            | [0x59, 0x58, 0x48, 0x29, 0xc8, 0x50, 0x90, 0x90]
            | [0x59, 0x58, 0x48, 0x0f, 0xaf, 0xc1, 0x50, 0x90] => {
                let rcx = pop(&mut memory, &mut rsp, rbp);
                let rax = pop(&mut memory, &mut rsp, rbp);
                let (op, value) = match b[3] {
                    0x01 => (3, rax.wrapping_add(rcx)),
                    0x29 => (4, rax.wrapping_sub(rcx)),
                    0x0f => (5, rax.wrapping_mul(rcx)),
                    _ => unreachable!(),
                };
                decoded.push((op, 0));
                push(&mut memory, &mut rsp, rbp, value);
            }
            [0x5f, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05] => {
                assert_eq!(i + 1, count);
                let rdi = pop(&mut memory, &mut rsp, rbp);
                assert_eq!(rsp, rbp);
                decoded.push((7, 0));
                return (rdi, decoded);
            }
            _ => panic!("unexpected machine bytes {b:02x?}"),
        }
    }
    panic!("no exact final exit");
}

#[test]
fn original_rable_target_lowers_runtime_postfix_without_evaluating_it() {
    let p = mir();
    let cases: Vec<Vec<(u8, u8)>> = vec![
        vec![(1, 42), (7, 0)],
        vec![(1, 7), (6, 0), (2, 0), (1, 6), (5, 0), (7, 0)],
        vec![(1, 0), (1, 1), (4, 0), (7, 0)],
        vec![(1, 0), (1, 1), (4, 0), (1, 255), (5, 0), (7, 0)],
        vec![(1, 255), (1, 255), (5, 0), (1, 3), (3, 0), (7, 0)],
        vec![
            (1, 255),
            (6, 3),
            (1, 5),
            (6, 1),
            (2, 3),
            (2, 1),
            (4, 0),
            (7, 0),
        ],
        vec![
            (1, 1),
            (6, 0),
            (1, 2),
            (6, 1),
            (1, 3),
            (6, 2),
            (1, 4),
            (6, 3),
            (2, 0),
            (2, 1),
            (3, 0),
            (2, 2),
            (5, 0),
            (2, 3),
            (4, 0),
            (7, 0),
        ],
    ];
    for code in cases {
        let out = image(&p, &code, 0);
        assert_eq!(out, image(&p, &code, 0xa5));
        let (full, decoded) = decode(text(&out));
        assert_eq!(decoded, code);
        assert_eq!(full, reference(&code));
        // Linux reports only the low byte, not the full arithmetic result.
        assert_eq!(full as u8, reference(&code) as u8);
    }
    let equivalent_a = image(&p, &[(1, 42), (7, 0)], 0);
    let equivalent_b = image(&p, &[(1, 6), (1, 7), (5, 0), (7, 0)], 0);
    assert_ne!(equivalent_a, equivalent_b);
    assert_eq!(decode(text(&equivalent_a)).0, decode(text(&equivalent_b)).0);
}

#[test]
fn invalid_postfix_has_no_partial_elf_even_at_header_or_max_index() {
    let p = mir();
    type Malformed = (Vec<(u8, u8)>, u64, u8);
    let malformed: Vec<Malformed> = vec![
        (vec![], 0, 1),
        (vec![(1, 1)], 3, 1),
        (vec![(1, 1)], 34, 1),
        (vec![(8, 0), (7, 0)], 4, 2),
        (vec![(1, 1), (7, 1)], 4, 2),
        (vec![(1, 1), (1, 2), (3, 9), (7, 0)], 8, 2),
        (vec![(3, 0), (7, 0)], 4, 3),
        (vec![(1, 1), (1, 2), (7, 0)], 6, 3),
        (vec![(1, 1), (1, 2), (6, 0), (7, 0)], 8, 3),
        (vec![(2, 0), (7, 0)], 4, 4),
        (vec![(1, 1), (6, 4), (7, 0)], 6, 4),
        (vec![(1, 1), (6, 0), (1, 2), (6, 0), (1, 3), (7, 0)], 12, 4),
        (vec![(1, 1), (7, 0), (7, 0)], 6, 5),
        (vec![(1, 1), (1, 2), (3, 0)], 6, 5),
    ];
    for (code, used, error) in malformed {
        let packed = words(&code, 0xa5);
        for index in [0, 12, 22, 23, 39, u64::MAX] {
            assert_eq!(observe(&p, &packed, used, index), (0, 0, error), "{code:?}");
        }
    }
}

#[test]
fn pack_preserves_every_little_endian_word() {
    let p = mir();
    let input: Vec<u16> = (0..16).map(|i| (i * 4011 + 233) as u16).collect();
    let expect: Vec<_> = input
        .as_chunks::<4>()
        .0
        .iter()
        .map(|w| {
            let bytes: Vec<_> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
            Value::U64(u64::from_le_bytes(bytes.try_into().unwrap()))
        })
        .collect();
    assert_eq!(
        execute(
            &p,
            "pack_case",
            &[Value::Array(input.into_iter().map(Value::U16).collect())],
            1_000_000
        ),
        Outcome::Returned(Value::Array(expect)),
    );
}

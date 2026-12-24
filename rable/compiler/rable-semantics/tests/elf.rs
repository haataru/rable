use rable_semantics::{Outcome, Value, compare_linux_exit, compare_model_return, model_linux_elf};
const BASE: u64 = 0x40_0000;
fn put(b: &mut [u8], i: usize, n: usize, v: u64) {
    b[i..i + n].copy_from_slice(&v.to_le_bytes()[..n]);
}
fn elf(text: &[u8]) -> Vec<u8> {
    let mut b = vec![0; 128];
    b.extend_from_slice(text);
    let end = b.len() as u64;
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    put(&mut b, 16, 2, 2);
    put(&mut b, 18, 2, 62);
    put(&mut b, 20, 4, 1);
    put(&mut b, 24, 8, BASE + 128);
    put(&mut b, 32, 8, 64);
    put(&mut b, 52, 2, 64);
    put(&mut b, 54, 2, 56);
    put(&mut b, 56, 2, 1);
    put(&mut b, 64, 4, 1);
    put(&mut b, 68, 4, 5);
    put(&mut b, 80, 8, BASE);
    put(&mut b, 88, 8, BASE);
    put(&mut b, 96, 8, end);
    put(&mut b, 104, 8, end);
    put(&mut b, 112, 8, 4096);
    b
}
fn answer() -> Vec<u8> {
    // _start: call main; mov %rax,%rdi; mov $60,%eax; syscall; ud2
    let mut b = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    // main: push rbp; mov rsp,rbp; mov eax,298; pop rbp; ret
    b.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0xb8, 0x2a, 1, 0, 0, 0x5d, 0xc3]);
    elf(&b)
}
#[test]
fn model_observes_full_abi_value_and_truncated_exit() {
    let obs = model_linux_elf(&answer(), 32).unwrap();
    assert_eq!(obs.exit, 42);
    assert_eq!(obs.exit_arg, 298);
    assert_eq!(obs.instructions, 9);
    assert!(compare_model_return(&Outcome::Returned(Value::I64(298)), &obs).is_ok());
    // wait(2) alone cannot distinguish these two. The model can.
    let wrong = Outcome::Returned(Value::I64(42));
    assert!(compare_linux_exit(&wrong, obs.exit.into()).is_ok());
    assert!(compare_model_return(&wrong, &obs).is_err());
}
#[test]
fn exhausted_unknown_and_malformed_never_count_as_validation() {
    assert!(
        model_linux_elf(&answer(), 1)
            .unwrap_err()
            .contains("budget")
    );
    assert!(
        model_linux_elf(&elf(&[0x0f, 0x0b]), 10)
            .unwrap_err()
            .contains("unsupported")
    );
    assert!(model_linux_elf(&elf(&[0x0f, 0x05]), 10).is_err());
    let image = answer();
    for cut in 0..image.len() {
        assert!(model_linux_elf(&image[..cut], 32).is_err());
    }
}
#[test]
fn signed_and_unsigned_flags_differ() {
    // Load EAX=0xffffffff, CMP EAX,1, SETL DIL, MOVZX EDI,DIL. Signed -1<1.
    let mut t = vec![
        0xb8, 0xff, 0xff, 0xff, 0xff, 0x83, 0xf8, 1, 0x40, 0x0f, 0x9c, 0xc7, 0x40, 0x0f, 0xb6,
        0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ];
    assert_eq!(model_linux_elf(&elf(&t), 20).unwrap().exit, 1);
    t[10] = 0x92; // SETB unsigned: 0xffffffff is not below one.
    assert_eq!(model_linux_elf(&elf(&t), 20).unwrap().exit, 0);
}

#[test]
fn irrelevant_high_bits_after_byte_write_are_not_assumed_zero() {
    // AL and CL are defined, the remaining bits are not. AND ECX,EAX
    // preserves uncertainty above bit 7, but MOVZX EDI,AL discards it.
    let mut t = vec![
        0xb0, 0x55, 0xb1, 0x36, 0x21, 0xc8, 0x0f, 0xb6, 0xf8, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ];
    assert_eq!(model_linux_elf(&elf(&t), 16).unwrap().exit, 0x14);
    // Replacing the zero-extension by MOV EDI,EAX would depend on unknown bits.
    t.splice(6..9, [0x89, 0xc7]);
    assert!(model_linux_elf(&elf(&t), 16).is_err());
}

#[test]
fn negation_updates_flags_but_not_preserves_them() {
    // NEG of INT64_MIN wraps in the CPU, and sets OF.
    let mut trace = vec![
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0x80, 0x48, 0xf7, 0xd8, // neg rax
        0x48, 0xf7, 0xd0, // not rax
        0x40, 0x0f, 0x90, 0xc7, // seto dil
        0x40, 0x0f, 0xb6, 0xff, // movzx edi,dil
        0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ];
    assert_eq!(model_linux_elf(&elf(&trace), 32).unwrap().exit, 1);
    trace[9] = 0x00; // negating zero never overflows
    assert_eq!(model_linux_elf(&elf(&trace), 32).unwrap().exit, 0);
}

#[test]
fn nested_direct_calls_preserve_stack_arguments_and_returns() {
    // Actual machine bytes for the same entry ABI, with a second scalar helper.
    let mut trace = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    trace.extend_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, // push rbp; mov rbp,rsp
        0x48, 0x83, 0xec, 0x10, // sub rsp,16
        0xbf, 20, 0, 0, 0, // mov edi,20
        0x48, 0xc7, 0x04, 0x24, 22, 0, 0, 0, // mov qword ptr [rsp],22
        0xe8, 6, 0, 0, 0, // call helper
        0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3, // add rsp,16; pop rbp; ret
        0x48, 0x8b, 0x44, 0x24, 0x08, // helper: mov rax,[rsp+8]
        0x48, 0x01, 0xf8, 0xc3, // add rax,rdi; ret
    ]);
    let got = model_linux_elf(&elf(&trace), 64).unwrap();
    assert_eq!(got.exit_arg, 42);
    assert!(compare_model_return(&Outcome::Returned(Value::I64(42)), &got).is_ok());
}

#[test]
fn full_exit_arg_distinguishes_sign_extended_from_truncated_narrow_result() {
    use rable_semantics::ElfObservation;
    let signed = [
        Outcome::Returned(Value::I8(-1)),
        Outcome::Returned(Value::I16(-1)),
        Outcome::Returned(Value::I32(-1)),
    ];
    for value in signed {
        let correct = ElfObservation {
            exit: 255,
            exit_arg: u64::MAX,
            instructions: 0,
        };
        let incorrect = ElfObservation {
            exit: 255,
            exit_arg: 255,
            instructions: 0,
        };
        assert!(compare_model_return(&value, &correct).is_ok());
        assert!(compare_model_return(&value, &incorrect).is_err());
        assert!(compare_linux_exit(&value, 255).is_ok());
    }
    for value in [
        Outcome::Returned(Value::U8(255)),
        Outcome::Returned(Value::U16(255)),
        Outcome::Returned(Value::U32(255)),
    ] {
        assert!(
            compare_model_return(
                &value,
                &ElfObservation {
                    exit: 255,
                    exit_arg: 255,
                    instructions: 0
                }
            )
            .is_ok()
        );
        assert!(
            compare_model_return(
                &value,
                &ElfObservation {
                    exit: 255,
                    exit_arg: u64::MAX,
                    instructions: 0
                }
            )
            .is_err()
        );
    }
}

#[test]
fn caller_owned_out_slot_is_written_across_call_and_read_only_after_return() {
    // Entry stub calls main; main reserves two stack words, passes RSP as the
    // helper's private output pointer, and reads only the second result word.
    let mut trace = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    trace.extend_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, // push rbp; mov rbp,rsp
        0x48, 0x83, 0xec, 0x10, // sub rsp,16
        0x48, 0x89, 0xe7, // mov rdi,rsp
        0xe8, 11, 0, 0, 0, // call helper
        0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3, // add rsp,16; pop rbp; ret
        0x48, 0xc7, 0x07, 1, 0, 0, 0, // helper: mov qword ptr [rdi],1
    ]);
    let second = trace.len();
    trace.extend_from_slice(&[
        0x48, 0xc7, 0x47, 0x08, 42, 0, 0, 0, // mov qword ptr [rdi+8],42
        0x31, 0xc0, 0xc3, // xor eax,eax; ret
    ]);
    let got = model_linux_elf(&elf(&trace), 64).unwrap();
    assert_eq!(got.exit_arg, 42);
    // In a fresh frame, absence of a store cannot be treated as initialized.
    trace[second..second + 8].fill(0x90);
    assert!(
        model_linux_elf(&elf(&trace), 64)
            .unwrap_err()
            .contains("uninitialized stack read")
    );
}

#[test]
fn shared_caller_stack_pointer_can_be_forwarded_to_read_only_helper() {
    // Hosted main stores a scalar into its own frame, passes that frame's
    // address, and calls a second function that forwards the same pointer
    // to the final read-only helper. This tests the modeled stack/ABI loads,
    // not a general machine-pointer provenance theorem.
    let mut trace = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    trace.extend_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, // push rbp; mov rbp,rsp
        0x48, 0x83, 0xec, 0x10, // sub rsp,16
    ]);
    let store = trace.len();
    trace.extend_from_slice(&[
        0x48, 0xc7, 0x44, 0x24, 0x08, 42, 0, 0, 0, // mov qword ptr [rsp+8],42
        0x48, 0x89, 0xe7, // mov rdi,rsp
        0xe8, 6, 0, 0, 0, // call relay
        0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3, // add rsp,16; pop rbp; ret
        0xe8, 1, 0, 0, 0, 0xc3, // relay: call read; ret
        0x48, 0x8b, 0x47, 0x08, 0xc3, // read: mov rax,[rdi+8]; ret
    ]);
    let observed = model_linux_elf(&elf(&trace), 64).unwrap();
    assert_eq!(observed.exit_arg, 42);
    trace[store..store + 9].fill(0x90);
    assert!(
        model_linux_elf(&elf(&trace), 64)
            .unwrap_err()
            .contains("uninitialized stack read")
    );
}

#[test]
fn forwarded_exclusive_stack_reference_write_is_visible_to_caller() {
    // Main initializes an ordinary local cell to 9, then a nested helper
    // receives that same array address and updates the cell to 42.
    // Main observes the new stack value, not a copied argument/result.
    let mut trace = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    trace.extend_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, // push rbp; mov rbp,rsp
        0x48, 0x83, 0xec, 0x10, // sub rsp,16
        0x48, 0xc7, 0x44, 0x24, 0x08, 9, 0, 0, 0, // mov qword ptr [rsp+8],9
        0x48, 0x89, 0xe7, // mov rdi,rsp
        0xe8, 11, 0, 0, 0, // call relay
        0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3, // add rsp,16; pop rbp; ret
        0xe8, 1, 0, 0, 0, 0xc3, // relay: call modify; ret
    ]);
    let mutation = trace.len();
    trace.extend_from_slice(&[
        0x48, 0xc7, 0x47, 0x08, 42, 0, 0, 0, // modify: mov qword ptr [rdi+8],42
        0x31, 0xc0, 0xc3, // xor eax,eax; ret
    ]);
    let expected = Outcome::Returned(Value::I64(42));
    let observed = model_linux_elf(&elf(&trace), 64).unwrap();
    assert!(compare_model_return(&expected, &observed).is_ok());
    // If the effect is missing, the model observes the initialized old value.
    trace[mutation..mutation + 8].fill(0x90);
    let stale = model_linux_elf(&elf(&trace), 64).unwrap();
    assert_eq!(stale.exit_arg, 9);
    assert!(compare_model_return(&expected, &stale).is_err());
}

#[test]
fn dynamic_shared_slice_pointer_and_length_are_forwarded_as_two_words() {
    // A caller forms the address of an initialized interior cell, supplies
    // length 1 as a separate argument, and forwards both plus index 0.
    // The final helper checks the relative length and reads the signed cell.
    let mut trace = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    trace.extend_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, // push rbp; mov rbp,rsp
        0x48, 0x83, 0xec, 0x10, // sub rsp,16
        0x48, 0xc7, 0x44, 0x24, 0x08, 0xd3, 0xfe, 0xff, 0xff, // [rsp+8] = -301
        0x48, 0x8d, 0x7c, 0x24, 0x08, // lea rdi,[rsp+8]
        0xbe, // mov esi,len
    ]);
    let len = trace.len();
    trace.extend_from_slice(&[
        1, 0, 0, 0, 0x31, 0xd2, // len=1; xor edx,edx
        0xe8, 6, 0, 0, 0, // call relay
        0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3, // add rsp,16; pop rbp; ret
        0xe8, 1, 0, 0, 0, 0xc3, // relay: call read; ret
        0x48, 0x39, 0xf2, // cmp rdx,rsi
        0x73, 5, // jae invalid
        0x48, 0x8b, 0x04, 0xd7, 0xc3, // mov rax,[rdi+rdx*8]; ret
        0x0f, 0x0b, // invalid: ud2
    ]);
    let expected = Outcome::Returned(Value::I64(-301));
    let observed = model_linux_elf(&elf(&trace), 100).unwrap();
    assert!(compare_model_return(&expected, &observed).is_ok());
    // The same initialized physical cell is not readable from an empty view.
    trace[len] = 0;
    assert!(model_linux_elf(&elf(&trace), 100).is_err());
}

#[test]
fn dynamic_exclusive_slice_nested_store_changes_exact_caller_cell() {
    // Main initializes an ordinary stack cell and passes interior address,
    // active length and relative index through a nested helper. The helper
    // checks the relative length before writing; main observes the mutation.
    let mut trace = vec![
        0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    trace.extend_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, // push rbp; mov rbp,rsp
        0x48, 0x83, 0xec, 0x10, // sub rsp,16
        0x48, 0xc7, 0x44, 0x24, 0x08, 9, 0, 0, 0, // [rsp+8] = 9
        0x48, 0x8d, 0x7c, 0x24, 0x08, // lea rdi,[rsp+8]
        0xbe, // mov esi,len
    ]);
    let len = trace.len();
    trace.extend_from_slice(&[
        1, 0, 0, 0, 0x31, 0xd2, // len=1; xor edx,edx
        0xe8, 11, 0, 0, 0, // call relay
        0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3, // add rsp,16; pop rbp; ret
        0xe8, 1, 0, 0, 0, 0xc3, // relay: call mutate; ret
        0x48, 0x39, 0xf2, // cmp rdx,rsi
        0x73, 11, // jae invalid
        0x48, 0xc7, 0x04, 0xd7, 0xd3, 0xfe, 0xff, 0xff, // [rdi+rdx*8] = -301
        0x31, 0xc0, 0xc3, // xor eax,eax; ret
        0x0f, 0x0b, // invalid: ud2
    ]);
    let expected = Outcome::Returned(Value::I64(-301));
    let observed = model_linux_elf(&elf(&trace), 100).unwrap();
    assert!(compare_model_return(&expected, &observed).is_ok());
    // An initialized backing cell is not writable through an empty view.
    trace[len] = 0;
    assert!(model_linux_elf(&elf(&trace), 100).is_err());
}

#[test]
fn scalar_shift_uses_machine_width_and_signed_arithmetic() {
    let suffix = [0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]; // RDI=RAX; exit
    for (opcode, result) in [
        (0xe0, 0xffff_ffff_ffff_fffc),
        (0xe8, 0x7fff_ffff_ffff_ffff),
        (0xf8, u64::MAX),
    ] {
        let mut bytes = vec![
            0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, // RAX=-2
            0xb1, 1, 0x48, 0xd3, opcode,
        ]; // CL=1; SHL/SHR/SAR RAX,CL
        bytes.extend(suffix);
        assert_eq!(model_linux_elf(&elf(&bytes), 32).unwrap().exit_arg, result);
        bytes[11] = 64; // masked zero *native* count, not a valid Rable source count
        assert_eq!(
            model_linux_elf(&elf(&bytes), 32).unwrap().exit_arg,
            (-2i64) as u64
        );
    }
    let mut bytes = vec![
        0xb8, 0, 0, 0, 0x80, // EAX=0x80000000
        0xc1, 0xf8, 31,
    ]; // SAR EAX,31 (not a signed narrow ABI return yet)
    bytes.extend(suffix);
    assert_eq!(
        model_linux_elf(&elf(&bytes), 32).unwrap().exit_arg,
        u32::MAX as u64
    );
}

#[test]
fn scalar_shift_flags_zero_preserves_and_multibit_overflow_unknown() {
    let mut bytes = vec![
        0xb8, 0, 0, 0, 0x80, 0xd1, 0xe0, // SHL EAX,1 => zero, CF=OF=1
        0xc1, 0xe0, 0, // SHL EAX,0 => preserves flags
        0x40, 0x0f, 0x90, 0xc7, // SETO DIL
        0x40, 0x0f, 0xb6, 0xff, // MOVZX EDI,DIL
        0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ];
    assert_eq!(model_linux_elf(&elf(&bytes), 32).unwrap().exit_arg, 1);
    bytes[9] = 2; // OF is undefined for a multi-bit shift; no false observation
    assert!(model_linux_elf(&elf(&bytes), 32).is_err());
}

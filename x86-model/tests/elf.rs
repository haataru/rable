use rable_x86_model::model_linux_elf;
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
    let expected = 42;
    let observed = model_linux_elf(&elf(&trace), 64).unwrap();
    assert_eq!(observed.exit_arg, expected);
    // If the effect is missing, the model observes the initialized old value.
    trace[mutation..mutation + 8].fill(0x90);
    let stale = model_linux_elf(&elf(&trace), 64).unwrap();
    assert_eq!(stale.exit_arg, 9);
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
    let expected = (-301i64) as u64;
    let observed = model_linux_elf(&elf(&trace), 100).unwrap();
    assert_eq!(observed.exit_arg, expected);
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
    let expected = (-301i64) as u64;
    let observed = model_linux_elf(&elf(&trace), 100).unwrap();
    assert_eq!(observed.exit_arg, expected);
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

#[test]
fn writable_segment_is_zero_filled_and_profile_opt_in_only() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    fn with_static(code: &[u8], flags: u64, memsz: u64) -> Vec<u8> {
        let mut b = elf(&[0; 64]); // room for the second program header
        b.extend_from_slice(code);
        let end = b.len();
        b.push(19); // one file-backed byte, remainder is zero-tail
        put(&mut b, 24, 8, BASE + 192);
        put(&mut b, 56, 2, 2);
        put(&mut b, 96, 8, end as u64);
        put(&mut b, 104, 8, end as u64);
        put(&mut b, 120, 4, 1);
        put(&mut b, 124, 4, flags);
        put(&mut b, 128, 8, end as u64);
        put(&mut b, 136, 8, 0x500000);
        put(&mut b, 144, 8, 0x500000);
        put(&mut b, 152, 8, 1);
        put(&mut b, 160, 8, memsz);
        put(&mut b, 168, 8, 1);
        b
    }
    let mut code = vec![
        0xb8, 0, 0, 0x50, 0, // mov eax,0x500000
        0x0f, 0xb6, 0x38, // movzx edi,byte ptr [rax]
        0x0f, 0xb6, 0x48, 1, // movzx ecx,byte ptr [rax+1]
        0x01, 0xcf, // add edi,ecx
    ];
    let tail = [0xb8, 60, 0, 0, 0, 0x0f, 0x05];
    let mut first = code.clone();
    first.extend(tail);
    let image = with_static(&first, 6, 16);
    assert!(model_linux_elf(&image, 64).is_err());
    assert_eq!(
        model_linux_byte_buffer_elf(&image, 64, 0).unwrap().exit_arg,
        19
    );
    code.extend([
        0xc6, 0x40, 1, 23, // mov byte ptr [rax+1],23
        0x0f, 0xb6, 0x48, 1, 0x01, 0xcf,
    ]); // reread and add
    code.extend(tail);
    assert_eq!(
        model_linux_byte_buffer_elf(&with_static(&code, 6, 16), 64, 0)
            .unwrap()
            .exit_arg,
        42
    );
    assert!(model_linux_byte_buffer_elf(&with_static(&code, 7, 16), 64, 0).is_err());
    assert!(model_linux_byte_buffer_elf(&with_static(&code, 6, 1), 64, 0).is_err());
    assert!(model_linux_byte_buffer_elf(&with_static(&code, 6, 65537), 64, 0).is_err());
}

#[test]
fn inc_preserves_carry_and_sbb_self_needs_no_initial_operand() {
    let image = elf(&[
        0x31, 0xc0, // xor eax,eax
        0x83, 0xf8, 1, // cmp eax,1 -> CF=1
        0xff, 0xc0, // inc eax (CF unchanged)
        0x19, 0xff, // sbb edi,edi -> 0xffffffff
        0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ]);
    assert!(model_linux_elf(&image, 64).is_err());
    let output = rable_x86_model::model_linux_byte_buffer_elf(&image, 64, 0).unwrap();
    assert_eq!(output.exit_arg, u32::MAX as u64);
}

#[test]
fn byte_profile_register_call_requires_known_executable_target() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    fn trace(target: u64) -> Vec<u8> {
        let mut code = vec![0x49, 0xba]; // movabs r10,target
        code.extend_from_slice(&target.to_le_bytes());
        code.extend([
            0x41, 0xff, 0xd2, // call r10
            0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, // exit(rax)
            0xb8, 42, 0, 0, 0, 0xc3,
        ]); // function exactly at +23
        elf(&code)
    }
    let good = trace(BASE + 128 + 23);
    assert!(model_linux_elf(&good, 64).unwrap_err().contains("indirect"));
    assert_eq!(
        model_linux_byte_buffer_elf(&good, 64, 0).unwrap().exit_arg,
        42
    );
    assert!(
        model_linux_byte_buffer_elf(&trace(BASE + 0x100000), 64, 0)
            .unwrap_err()
            .contains("outside executable bytes")
    );
    let unknown = elf(&[0x41, 0xff, 0xd2]);
    assert!(
        model_linux_byte_buffer_elf(&unknown, 64, 0)
            .unwrap_err()
            .contains("unspecified register")
    );
    // Memory-indirect calls and indirect jumps remain unsupported.
    for code in [[0xff, 0x10], [0xff, 0xe0]] {
        assert!(
            model_linux_byte_buffer_elf(&elf(&code), 64, 0)
                .unwrap_err()
                .contains("indirect")
        );
    }
}

#[test]
fn byte_profile_register_copy_preserves_unspecified_high_bits() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    let copy = [
        0x41, 0xb3, 42, // mov r11b,42
        0x4c, 0x89, 0xdf,
    ]; // mov rdi,r11
    let exit = [0xb8, 60, 0, 0, 0, 0x0f, 0x05];
    let mut trace = copy.to_vec();
    trace.extend(exit);
    // The full exit argument still has unknown bits.
    assert!(
        model_linux_byte_buffer_elf(&elf(&trace), 64, 0)
            .unwrap_err()
            .contains("unspecified")
    );
    let mut trace = copy.to_vec();
    trace.extend([0x40, 0x0f, 0xb6, 0xff]); // movzx edi,dil
    trace.extend(exit);
    assert_eq!(
        model_linux_byte_buffer_elf(&elf(&trace), 64, 0)
            .unwrap()
            .exit_arg,
        42
    );
    assert!(model_linux_elf(&elf(&trace), 64).is_err());
}

fn stdio_scratch() -> Vec<u8> {
    vec![
        0xc6, 0x44, 0x24, 0xff, 17, // mov byte ptr [rsp-1],17
        0x48, 0x8d, 0x74, 0x24, 0xff, // lea rsi,[rsp-1]
        0xba, 1, 0, 0, 0,
    ] // mov edx,1
}
fn read_byte() -> [u8; 6] {
    [0x31, 0xc0, 0x31, 0xff, 0x0f, 0x05]
}
fn write_byte() -> [u8; 12] {
    [0xb8, 1, 0, 0, 0, 0xbf, 1, 0, 0, 0, 0x0f, 0x05]
}
fn exit_rax() -> [u8; 10] {
    [0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]
}

#[test]
fn stdio_observes_data_and_preserves_scratch_on_eof_or_error() {
    use rable_x86_model::{
        Stdin, StdioPolicy, Stdout, WriteObservation, model_linux_byte_buffer_elf,
        model_linux_stdio_elf,
    };
    let mut trace = stdio_scratch();
    trace.extend(read_byte());
    trace.extend(write_byte());
    trace.extend(exit_rax());
    let image = elf(&trace);
    // The existing scalar and byte-buffer models do not gain stdio.
    assert!(model_linux_elf(&image, 64).is_err());
    assert!(model_linux_byte_buffer_elf(&image, 64, 0).is_err());
    for (stdin, byte) in [
        (Stdin::Byte(0), 0),
        (Stdin::Byte(255), 255),
        (Stdin::Eof, 17),
        (Stdin::Error, 17),
    ] {
        for stdout in [Stdout::Success, Stdout::Error] {
            let obs = model_linux_stdio_elf(
                &image,
                64,
                StdioPolicy {
                    stdin,
                    stdout,
                    allow_mmap_at_most: None,
                },
            )
            .unwrap();
            assert_eq!(obs.stdin, Some(stdin));
            assert_eq!(
                obs.stdout,
                Some(WriteObservation {
                    byte,
                    outcome: stdout
                })
            );
            assert_eq!(
                obs.stdout_byte(),
                (stdout == Stdout::Success).then_some(byte)
            );
            assert_eq!(
                obs.elf.exit_arg,
                if stdout == Stdout::Success {
                    1
                } else {
                    (-9i64) as u64
                }
            );
        }
    }
}

#[test]
fn stdio_rejects_nonprofile_descriptors_counts_addresses_and_repetition() {
    use rable_x86_model::{Stdin, StdioPolicy, Stdout, model_linux_stdio_elf};
    let policy = StdioPolicy {
        stdin: Stdin::Byte(7),
        stdout: Stdout::Success,
        allow_mmap_at_most: None,
    };
    let mut invalid_count = stdio_scratch();
    invalid_count[11] = 2;
    invalid_count.extend(read_byte());
    let mut invalid_address = stdio_scratch();
    invalid_address[9] = 0xfe;
    invalid_address.extend(read_byte());
    let mut unspecified = stdio_scratch();
    unspecified.drain(..5);
    unspecified.extend(read_byte());
    let mut invalid_fd = stdio_scratch();
    invalid_fd.extend([0x31, 0xc0, 0xbf, 2, 0, 0, 0, 0x0f, 0x05]);
    for trace in [invalid_count, invalid_address, invalid_fd] {
        assert!(
            model_linux_stdio_elf(&elf(&trace), 64, policy)
                .unwrap_err()
                .contains("unsupported one-byte")
        );
    }
    assert!(
        model_linux_stdio_elf(&elf(&unspecified), 64, policy)
            .unwrap_err()
            .contains("scratch byte is unspecified")
    );
    let mut repeated = stdio_scratch();
    repeated.extend(read_byte());
    repeated.extend(read_byte());
    assert!(
        model_linux_stdio_elf(&elf(&repeated), 64, policy)
            .unwrap_err()
            .contains("repeated stdin")
    );
    let mut repeated = stdio_scratch();
    repeated.extend(write_byte());
    repeated.extend(write_byte());
    assert!(
        model_linux_stdio_elf(&elf(&repeated), 64, policy)
            .unwrap_err()
            .contains("repeated stdout")
    );
    // An Io-only policy never enables mmap or other syscalls.
    for number in [9, 11, 39] {
        assert!(
            model_linux_stdio_elf(&elf(&[0xb8, number, 0, 0, 0, 0x0f, 0x05]), 64, policy)
                .unwrap_err()
                .contains("unsupported Linux syscall")
        );
    }
}

#[test]
fn stdio_profile_never_reports_exit_on_exhausted_fuel() {
    use rable_x86_model::{Stdin, StdioPolicy, Stdout, model_linux_stdio_elf};
    let mut trace = stdio_scratch();
    trace.extend(write_byte());
    trace.extend(exit_rax());
    let policy = StdioPolicy {
        stdin: Stdin::Eof,
        stdout: Stdout::Success,
        allow_mmap_at_most: None,
    };
    let image = elf(&trace);
    let obs = model_linux_stdio_elf(&image, 64, policy).unwrap();
    assert_eq!(obs.stdin, None);
    assert_eq!(obs.stdout_byte(), Some(17));
    assert!(
        model_linux_stdio_elf(&image, obs.elf.instructions - 1, policy)
            .unwrap_err()
            .contains("budget exhausted")
    );
}

#[test]
fn byte_profile_dec_preserves_carry_and_reports_signed_overflow() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    let mut trace = vec![
        0x31, 0xc0, 0x83, 0xf8, 1, // xor eax,eax; cmp eax,1 -> CF=1
        0xff, 0xc8, 0x19, 0xff,
    ]; // dec eax; sbb edi,edi -> 0xffffffff
    trace.extend([0xb8, 60, 0, 0, 0, 0x0f, 0x05]);
    let image = elf(&trace);
    assert!(model_linux_elf(&image, 64).is_err());
    assert_eq!(
        model_linux_byte_buffer_elf(&image, 64, 0).unwrap().exit_arg,
        u32::MAX as u64
    );
    let image = elf(&[
        0xb8, 0, 0, 0, 0x80, // mov eax,i32::MIN
        0xff, 0xc8, // dec eax -> i32::MAX with OF
        0x40, 0x0f, 0x90, 0xc7, // seto dil
        0x40, 0x0f, 0xb6, 0xff, // movzx edi,dil
        0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ]);
    assert_eq!(
        model_linux_byte_buffer_elf(&image, 64, 0).unwrap().exit_arg,
        1
    );
}

#[test]
fn byte_profile_jns_reads_only_known_sign_flag() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    fn trace(value: u32) -> Vec<u8> {
        let mut code = vec![0xb8];
        code.extend(value.to_le_bytes());
        code.extend([
            0x85, 0xc0, // test eax,eax
            0x79, 7, // jns positive: skip mov edi,1; jmp
            0xbf, 1, 0, 0, 0, 0xeb, 5, 0xbf, 2, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
        ]);
        elf(&code)
    }
    assert_eq!(
        model_linux_byte_buffer_elf(&trace(0), 64, 0)
            .unwrap()
            .exit_arg,
        2
    );
    assert_eq!(
        model_linux_byte_buffer_elf(&trace(0x80000000), 64, 0)
            .unwrap()
            .exit_arg,
        1
    );
    assert!(
        model_linux_byte_buffer_elf(&elf(&[0x79, 0]), 64, 0)
            .unwrap_err()
            .contains("unspecified condition")
    );
}

#[test]
fn byte_profile_cmovns_uses_sign_not_signed_order_and_preserves_flags() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    fn trace(value: u64, cmp: bool) -> Vec<u8> {
        let mut code = vec![0x48, 0xb9]; // mov rcx,value
        code.extend(value.to_le_bytes());
        if cmp {
            code.extend([0x48, 0x83, 0xf9, 1]); // cmp rcx,1
        } else {
            code.extend([0x48, 0x85, 0xc9]); // test rcx,rcx
        }
        code.extend([
            0x48, 0xb8, 0x11, 0, 0, 0, 0x99, 0, 0, 0, // mov rax,0x9900000011
            0x48, 0xb9, 0x22, 0, 0, 0, 0x88, 0, 0, 0, // mov rcx,0x8800000022
            0x48, 0x0f, 0x49, 0xc8, // cmovns rcx,rax
            0x48, 0x89, 0xcf, // mov rdi,rcx
            // A second conditional move must see the very same sign flag.
            0x48, 0x0f, 0x49, 0xf8, // cmovns rdi,rax
            0xb8, 60, 0, 0, 0, 0x0f, 0x05,
        ]);
        elf(&code)
    }
    for (value, cmp, expected) in [
        (0, false, 0x9900000011),
        (1, false, 0x9900000011),
        (u64::MAX, false, 0x8800000022),
        // MIN-1 wraps to MAX with SF=0 and OF=1. CMOVNS still takes.
        (1 << 63, true, 0x9900000011),
        (0, true, 0x8800000022),
    ] {
        let image = trace(value, cmp);
        assert!(model_linux_elf(&image, 64).is_err());
        assert_eq!(
            model_linux_byte_buffer_elf(&image, 64, 0).unwrap().exit_arg,
            expected
        );
    }

    let unknown = elf(&[0x31, 0xc0, 0x0f, 0xa3, 0xc0, 0x48, 0x0f, 0x49, 0xc8]);
    // BT defines CF but not SF. No branch/conditional move can guess SF.
    assert!(
        model_linux_byte_buffer_elf(&unknown, 64, 0)
            .unwrap_err()
            .contains("unspecified condition")
    );
    let narrow = elf(&[0x31, 0xc0, 0x0f, 0x49, 0xc8]);
    let memory = elf(&[0x31, 0xc0, 0x48, 0x0f, 0x49, 0x0c, 0x24]);
    for image in [narrow, memory] {
        assert!(
            model_linux_byte_buffer_elf(&image, 64, 0)
                .unwrap_err()
                .contains("unsupported")
        );
    }
}

#[test]
fn byte_profile_bt_register_index_wraps_at_operand_width() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    fn trace(index: u32) -> Vec<u8> {
        let mut code = vec![0xb8, 0, 0, 0, 0x80, 0xb9]; // eax=1<<31; mov ecx,index
        code.extend(index.to_le_bytes());
        code.extend([
            0x0f, 0xa3, 0xc8, // bt eax,ecx
            0x40, 0x0f, 0x92, 0xc7, // setb dil
            0x40, 0x0f, 0xb6, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
        ]);
        elf(&code)
    }
    assert_eq!(
        model_linux_byte_buffer_elf(&trace(63), 64, 0)
            .unwrap()
            .exit_arg,
        1
    );
    assert_eq!(
        model_linux_byte_buffer_elf(&trace(32), 64, 0)
            .unwrap()
            .exit_arg,
        0
    );
    assert!(model_linux_elf(&trace(31), 64).is_err());
    // Memory bit-test addressing is deliberately not in the profile.
    assert!(
        model_linux_byte_buffer_elf(&elf(&[0x0f, 0xa3, 0x0c, 0x24]), 64, 0)
            .unwrap_err()
            .contains("unsupported x86 instruction")
    );
}

#[test]
fn byte_profile_accepts_cs_prefixed_alignment_nop_only() {
    use rable_x86_model::model_linux_byte_buffer_elf;
    let image = elf(&[
        0x2e, 0x0f, 0x1f, 0x00, // cs nop [rax], no memory/register read
        0xbf, 42, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ]);
    assert!(model_linux_elf(&image, 64).is_err());
    assert_eq!(
        model_linux_byte_buffer_elf(&image, 64, 0).unwrap().exit_arg,
        42
    );
    assert!(
        model_linux_byte_buffer_elf(&elf(&[0x2e, 0x8b, 0x00]), 64, 0)
            .unwrap_err()
            .contains("unsupported instruction or prefix")
    );
}

// A small trusted back-edge fixture: while successful-read count < N, read
// one byte into the stack scratch slot, break on non-data, return count.
fn stream_loop_elf(n: u8) -> Vec<u8> {
    fn branch(code: &mut Vec<u8>, opcode: u8) -> usize {
        code.extend([opcode, 0]);
        code.len() - 1
    }
    fn patch(code: &mut [u8], at: usize, target: usize) {
        let offset = i8::try_from(target as isize - (at + 1) as isize).unwrap();
        code[at] = offset as u8;
    }
    let mut code = vec![0x31, 0xdb]; // xor ebx,ebx
    let header = code.len();
    code.extend([0x83, 0xfb, n]); // cmp ebx,N
    let done = branch(&mut code, 0x73); // jae exit
    code.extend(stdio_scratch());
    code.extend(read_byte());
    code.extend([0x83, 0xf8, 1]); // cmp eax,1
    let nondata = branch(&mut code, 0x75); // jne exit
    code.extend([0xff, 0xc3]); // inc ebx
    let back = branch(&mut code, 0xeb); // jmp header
    let exit = code.len();
    code.extend([0x89, 0xd8]); // mov eax,ebx
    code.extend(exit_rax());
    patch(&mut code, done, exit);
    patch(&mut code, nondata, exit);
    patch(&mut code, back, header);
    elf(&code)
}

#[test]
fn decoded_stream_policy_observes_loop_count_and_exact_read_sequence() {
    use rable_x86_model::{
        Stdin, StdioPolicy, Stdout, StreamPolicy, model_linux_stdio_elf, model_linux_stream_elf,
    };
    let mut reads: Vec<_> = (0..64).map(|i| Stdin::Byte((i * 3) as u8)).collect();
    reads.push(Stdin::Eof);
    let image = stream_loop_elf(64);
    let obs = model_linux_stream_elf(
        &image,
        10_000,
        StreamPolicy {
            reads: &reads,
            max_reads: 64,
            allow_mmap_at_most: 0,
        },
    )
    .unwrap();
    assert_eq!(obs.elf.exit_arg, 64);
    assert_eq!(obs.reads, &reads[..64]);
    // Existing one-byte profile does not accept a stream loop.
    assert!(
        model_linux_stdio_elf(
            &image,
            10_000,
            StdioPolicy {
                stdin: Stdin::Byte(7),
                stdout: Stdout::Success,
                allow_mmap_at_most: None
            }
        )
        .unwrap_err()
        .contains("repeated stdin")
    );
    assert!(
        model_linux_stream_elf(
            &image,
            obs.elf.instructions - 1,
            StreamPolicy {
                reads: &reads,
                max_reads: 64,
                allow_mmap_at_most: 0
            }
        )
        .unwrap_err()
        .contains("budget exhausted")
    );
    let zero = model_linux_stream_elf(
        &stream_loop_elf(0),
        64,
        StreamPolicy {
            reads: &reads,
            max_reads: 0,
            allow_mmap_at_most: 0,
        },
    )
    .unwrap();
    assert_eq!(zero.elf.exit_arg, 0);
    assert!(zero.reads.is_empty());
}

#[test]
fn decoded_stream_does_not_invent_response_on_missing_schedule_or_exceed_bound() {
    use rable_x86_model::{Stdin, StreamPolicy, model_linux_stream_elf};
    let image = stream_loop_elf(3);
    for response in [Stdin::Eof, Stdin::Error] {
        let reads = [Stdin::Byte(255), response, Stdin::Byte(0)];
        let obs = model_linux_stream_elf(
            &image,
            1000,
            StreamPolicy {
                reads: &reads,
                max_reads: 3,
                allow_mmap_at_most: 0,
            },
        )
        .unwrap();
        assert_eq!(obs.elf.exit_arg, 1);
        assert_eq!(obs.reads, &reads[..2]);
    }
    let reads = [Stdin::Byte(0)];
    assert!(
        model_linux_stream_elf(
            &image,
            1000,
            StreamPolicy {
                reads: &reads,
                max_reads: 3,
                allow_mmap_at_most: 0
            }
        )
        .unwrap_err()
        .contains("schedule exhausted")
    );
    let reads = [Stdin::Byte(0), Stdin::Byte(255), Stdin::Eof];
    assert!(
        model_linux_stream_elf(
            &image,
            1000,
            StreamPolicy {
                reads: &reads,
                max_reads: 1,
                allow_mmap_at_most: 0
            }
        )
        .unwrap_err()
        .contains("read bound exhausted")
    );
    assert!(
        model_linux_stream_elf(
            &image,
            1000,
            StreamPolicy {
                reads: &reads,
                max_reads: 65,
                allow_mmap_at_most: 0
            }
        )
        .unwrap_err()
        .contains("outside bounded profile")
    );
}

#[test]
fn decoded_stream_policy_rejects_nonprofile_syscalls_and_scratch_addresses() {
    use rable_x86_model::{Stdin, StreamPolicy, model_linux_stream_elf};
    let policy = StreamPolicy {
        reads: &[Stdin::Byte(42)],
        max_reads: 1,
        allow_mmap_at_most: 0,
    };
    let mut output = stdio_scratch();
    output.extend(write_byte());
    output.extend(exit_rax());
    assert!(
        model_linux_stream_elf(&elf(&output), 64, policy)
            .unwrap_err()
            .contains("stdout unsupported")
    );
    let mut bad_addr = stdio_scratch();
    bad_addr[9] = 0xfe;
    bad_addr.extend(read_byte());
    let mut bad_count = stdio_scratch();
    bad_count[11] = 2;
    bad_count.extend(read_byte());
    let mut unspecified = stdio_scratch();
    unspecified.drain(..5);
    unspecified.extend(read_byte());
    let mut bad_fd = stdio_scratch();
    bad_fd.extend([0x31, 0xc0, 0xbf, 2, 0, 0, 0, 0x0f, 0x05]);
    for trace in [bad_addr, bad_count, bad_fd] {
        assert!(
            model_linux_stream_elf(&elf(&trace), 64, policy)
                .unwrap_err()
                .contains("unsupported one-byte")
        );
    }
    assert!(
        model_linux_stream_elf(&elf(&unspecified), 64, policy)
            .unwrap_err()
            .contains("unspecified")
    );
    assert!(
        model_linux_stream_elf(&elf(&[0xb8, 39, 0, 0, 0, 0x0f, 0x05]), 64, policy)
            .unwrap_err()
            .contains("unsupported Linux syscall")
    );
}

// A trusted synthetic mapped bulk loop: mmap N, repeatedly read into the
// exact remaining suffix, break on non-data, release mapping, exit(total).
fn bulk_loop_elf(n: u8, wrong_offset: bool) -> Vec<u8> {
    fn branch(c: &mut Vec<u8>, opcode: u8) -> usize {
        c.extend([opcode, 0]);
        c.len() - 1
    }
    fn patch(c: &mut [u8], at: usize, target: usize) {
        c[at] = i8::try_from(target as isize - at as isize - 1).unwrap() as u8;
    }
    if n == 0 {
        return elf(&[0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);
    }
    let mut c = vec![
        0xb8, 9, 0, 0, 0, // SYS_mmap
        0x31, 0xff, 0xbe, n, 0, 0, 0, 0xba, 3, 0, 0, 0, 0x41, 0xba, 0x22, 0, 0, 0, 0x49, 0xc7,
        0xc0, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0x0f, 0x05, 0x48, 0x85, 0xc0,
    ]; // test rax,rax
    let denied = branch(&mut c, 0x7e); // jle deny
    c.extend([0x48, 0x89, 0xc3, 0x45, 0x31, 0xe4]); // rbx=base; r12d=total=0
    let header = c.len();
    c.extend([0x41, 0x83, 0xfc, n]); // cmp r12d,N
    let bound = branch(&mut c, 0x73); // jae done
    c.extend([
        0xba, n, 0, 0, 0, 0x44, 0x29, 0xe2, // edx=N-total
        0x4a, 0x8d, 0x34, 0x23,
    ]); // lea rsi,[rbx+r12]
    if wrong_offset {
        c.extend([0x48, 0xff, 0xc6]);
    } // deliberately incorrect destination
    c.extend([0x31, 0xc0, 0x31, 0xff, 0x0f, 0x05, 0x48, 0x85, 0xc0]);
    let terminal = branch(&mut c, 0x7e); // jle done
    c.extend([0x49, 0x01, 0xc4]); // add r12,rax
    let back = branch(&mut c, 0xeb);
    let done = c.len();
    c.extend([
        0x48, 0x89, 0xdf, 0xbe, n, 0, 0, 0, 0xb8, 11, 0, 0, 0, 0x0f, 0x05, // munmap
        0x4c, 0x89, 0xe7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
    ]); // exit(total)
    let deny = c.len();
    c.extend([0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);
    patch(&mut c, denied, deny);
    patch(&mut c, bound, done);
    patch(&mut c, terminal, done);
    patch(&mut c, back, header);
    elf(&c)
}

#[test]
fn decoded_bulk_policy_observes_exact_remaining_sizes_and_variable_transfers() {
    use rable_x86_model::{
        BulkReadObservation, BulkResponseKind, BulkStdin, BulkStreamPolicy,
        model_linux_bulk_stream_elf,
    };
    let image = bulk_loop_elf(5, false);
    let reads = [
        BulkStdin::Data(&[0, 255]),
        BulkStdin::Data(&[17]),
        BulkStdin::Error,
        BulkStdin::Data(&[99]),
    ];
    let obs = model_linux_bulk_stream_elf(
        &image,
        1000,
        BulkStreamPolicy {
            reads: &reads,
            max_bytes: 5,
            allow_mmap_at_most: 5,
        },
    )
    .unwrap();
    assert_eq!(obs.elf.exit_arg, 3);
    assert_eq!(obs.total, 3);
    assert_eq!(
        obs.reads,
        [
            BulkReadObservation {
                response: BulkResponseKind::Data,
                requested: 5,
                actual: 2,
                status: 0,
                bytes: vec![0, 255]
            },
            BulkReadObservation {
                response: BulkResponseKind::Data,
                requested: 3,
                actual: 1,
                status: 0,
                bytes: vec![17]
            },
            BulkReadObservation {
                response: BulkResponseKind::Error,
                requested: 2,
                actual: 0,
                status: 2,
                bytes: vec![]
            },
        ]
    );
    let deny = model_linux_bulk_stream_elf(
        &image,
        1000,
        BulkStreamPolicy {
            reads: &reads,
            max_bytes: 5,
            allow_mmap_at_most: 0,
        },
    )
    .unwrap();
    assert_eq!(deny.elf.exit_arg, 0);
    assert!(deny.reads.is_empty());
    let zero = model_linux_bulk_stream_elf(
        &bulk_loop_elf(0, false),
        100,
        BulkStreamPolicy {
            reads: &reads,
            max_bytes: 0,
            allow_mmap_at_most: 0,
        },
    )
    .unwrap();
    assert_eq!(zero.elf.exit_arg, 0);
    assert!(zero.reads.is_empty());
}

#[test]
fn decoded_bulk_policy_fails_closed_on_missing_schedule_invalid_range_and_no_writes() {
    use rable_x86_model::{
        BulkStdin, BulkStreamPolicy, model_linux_bulk_stream_elf, model_linux_byte_buffer_elf,
    };
    let image = bulk_loop_elf(3, false);
    let reads = [BulkStdin::Data(&[1])];
    let policy = BulkStreamPolicy {
        reads: &reads,
        max_bytes: 3,
        allow_mmap_at_most: 3,
    };
    assert!(
        model_linux_bulk_stream_elf(&image, 1000, policy)
            .unwrap_err()
            .contains("schedule exhausted")
    );
    assert!(
        model_linux_bulk_stream_elf(&bulk_loop_elf(3, true), 1000, policy)
            .unwrap_err()
            .contains("exact remaining live mapping")
    );
    let wrong_bound = BulkStreamPolicy {
        max_bytes: 4,
        ..policy
    };
    assert!(
        model_linux_bulk_stream_elf(&image, 1000, wrong_bound)
            .unwrap_err()
            .contains("exact positive remaining")
    );
    for malformed in [BulkStdin::Data(&[]), BulkStdin::Data(&[0; 4])] {
        let reads = [malformed];
        assert!(
            model_linux_bulk_stream_elf(
                &image,
                1000,
                BulkStreamPolicy {
                    reads: &reads,
                    ..policy
                }
            )
            .unwrap_err()
            .contains("malformed bulk data")
        );
    }
    let mut trace = stdio_scratch();
    trace.extend(write_byte());
    trace.extend(exit_rax());
    assert!(
        model_linux_bulk_stream_elf(&elf(&trace), 64, policy)
            .unwrap_err()
            .contains("stdout unsupported")
    );
    let mut trace = stdio_scratch();
    trace.extend(read_byte());
    trace.extend(exit_rax());
    let policy = BulkStreamPolicy {
        max_bytes: 1,
        ..policy
    };
    assert!(
        model_linux_bulk_stream_elf(&elf(&trace), 64, policy)
            .unwrap_err()
            .contains("live mapping")
    );
    assert!(model_linux_byte_buffer_elf(&image, 1000, 3).is_err()); // old profile does not gain bulk reads
}

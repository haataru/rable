/* Fixed Multiboot v1 bootstrap for the journal's two-word scalar ABI.
 * The header explicitly describes a flat physical image, avoiding a need
 * for an ISO or generic host disk. Only this fixture's code is called.
 * No interrupt controller, scheduler, disk, network or system-call ABI. */
.set MB_MAGIC, 0x1badb002
.set MB_FLAGS, 0x00010003
.section .multiboot,"a",@progbits
.balign 4
multiboot_header:
    .long MB_MAGIC, MB_FLAGS, -(MB_MAGIC + MB_FLAGS)
    .long multiboot_header, image_start, image_load_end, image_bss_end, boot_entry

.section .text.boot,"ax",@progbits
.code32
.global boot_entry
.type boot_entry,@function
boot_entry:
    cli
    cld
    cmpl $0x2badb002, %eax
    jne boot_bad
    movl $boot_stack_top, %esp

    /* Three private, explicitly cleared page-table pages. Map exactly the
     * lower 64 MiB occupied by this isolated guest using 2 MiB pages. */
    xorl %eax, %eax
    movl $pml4, %edi
    movl $(3*4096/4), %ecx
    rep stosl
    movl $pdpt, %eax
    orl $3, %eax
    movl %eax, pml4
    movl $pd, %eax
    orl $3, %eax
    movl %eax, pdpt
    movl $pd, %edi
    movl $0x83, %eax
    movl $32, %ecx
1:
    movl %eax, (%edi)
    addl $0x200000, %eax
    addl $8, %edi
    loop 1b

    lgdt gdt_ptr
    movl %cr4, %eax
    orl $0x620, %eax             /* PAE, OSFXSR, OSXMMEXCPT */
    movl %eax, %cr4
    movl $pml4, %eax
    movl %eax, %cr3
    movl %cr0, %eax
    andl $0xfffffff3, %eax       /* clear EM and TS */
    orl $2, %eax
    movl %eax, %cr0
    movl $0xc0000080, %ecx      /* EFER on x86-64 */
    rdmsr
    orl $0x100, %eax            /* LME */
    wrmsr
    movl %cr0, %eax
    orl $0x80000000, %eax       /* paging with protected mode already set */
    movl %eax, %cr0
    ljmp $0x08, $long_entry

boot_bad:
    movb $33, %al
    outb %al, $0xe9
    movl $0x11, %eax
    outl %eax, $0xf4
2:  hlt
    jmp 2b

.code64
long_entry:
    movw $0x10, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %ss
    xorl %eax, %eax
    movw %ax, %fs
    movw %ax, %gs
    leaq boot_stack_top(%rip), %rsp
    andq $-16, %rsp
    xorq %rbp, %rbp
    fninit
    ldmxcsr mxcsr(%rip)

    leaq marker(%rip), %rsi
3:  lodsb
    testb %al, %al
    je 4f
    outb %al, $0xe9
    jmp 3b
4:
    /* SysV scalar ABI: RDI, RSI inputs and RAX, RDX aggregate return.
     * Each call has a 16-byte aligned caller stack. Don't truncate the
     * returned values to a Linux/process exit byte. */
    movl $4660, %edi
    movl $5, %esi
    call rable_entry_scalar
    call print_pair
    movl $65536, %edi
    xorl %esi, %esi
    call rable_entry_scalar
    call print_pair
    movl $0x10, %eax
    outl %eax, $0xf4              /* dedicated fixture exit; host checks trace */
5:  cli
    hlt
    jmp 5b
.size boot_entry, .-boot_entry

/* Print the *actual* returned status and value, hex width 16 each. */
.type print_pair,@function
print_pair:
    subq $8, %rsp
    movq %rax, %r8
    movq %rdx, %r9
    movq %r8, %rdi
    call print_hex
    movb $32, %al
    outb %al, $0xe9
    movq %r9, %rdi
    call print_hex
    movb $10, %al
    outb %al, $0xe9
    addq $8, %rsp
    ret
.size print_pair, .-print_pair

.type print_hex,@function
print_hex:
    movl $16, %ecx
6:
    movq %rdi, %rax
    shrq $60, %rax
    cmpb $9, %al
    jbe 7f
    addb $87, %al
    jmp 8f
7:  addb $48, %al
8:  outb %al, $0xe9
    shlq $4, %rdi
    loop 6b
    ret
.size print_hex, .-print_hex

.section .rodata.boot,"a",@progbits
.balign 8
gdt:
    .quad 0
    .quad 0x00af9a000000ffff
    .quad 0x00cf92000000ffff
gdt_end:
gdt_ptr:
    .word gdt_end-gdt-1
    .long gdt
.balign 4
mxcsr:
    .long 0x1f80
marker:
    .asciz "RABLE-JOURNAL 1\n"

.section .data.boot,"aw",@progbits
    .byte 0                       /* nonempty file-backed data segment */

.section .bss.boot,"aw",@nobits
.balign 4096
pml4: .skip 4096
pdpt: .skip 4096
pd:   .skip 4096
.balign 16
boot_stack: .skip 131072
boot_stack_top:

.section .note.GNU-stack,"",@progbits

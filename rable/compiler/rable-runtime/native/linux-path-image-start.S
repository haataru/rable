
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    mov %rsp,%r12
    sub $80,%rsp
    xor %eax,%eax
    mov %rax,0(%rsp)
    mov %rax,8(%rsp)
    mov %rax,16(%rsp)
    mov %rax,24(%rsp)
    mov %rax,32(%rsp)
    mov %rax,40(%rsp)
    mov %rax,48(%rsp)
    mov %rax,56(%rsp)
    mov %rax,64(%rsp)
    mov %rax,72(%rsp)
    mov $141,%esi
    cmpq $3,0(%r12)
    jne .Lhandoff
    cmpq $0,32(%r12)
    jne .Lhandoff
    mov 16(%r12),%rsi
    lea 0(%rsp),%rdx
    call rable_path_pair_scan
    mov %rax,64(%rsp)
    mov 24(%r12),%rsi
    lea 32(%rsp),%rdx
    call rable_path_pair_scan
    mov %rax,72(%rsp)
    xor %esi,%esi
.Lhandoff:
    mov %rsp,%rdi
    call rable_path_pair_handoff
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start

.type rable_path_pair_scan,@function
rable_path_pair_scan:
    xor %eax,%eax
.Lscan:
    movzbl (%rsi,%rax),%ecx
    test %ecx,%ecx
    je .Ldone
    cmp $32,%rax
    je .Llong
    mov %cl,(%rdx,%rax)
    add $1,%rax
    jmp .Lscan
.Llong:
    add $1,%rax
.Ldone:
    ret
.size rable_path_pair_scan,.-rable_path_pair_scan

.section .note.GNU-stack,"",@progbits

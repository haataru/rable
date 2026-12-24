.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call test_buffer
    mov %eax,%edi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits

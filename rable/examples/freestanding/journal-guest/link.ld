/* Ordinary x86-64 linkage at a fixed physical address. The Multiboot
 * address fields select a flat loader for this *one* static test image. */
OUTPUT_FORMAT(elf64-x86-64)
ENTRY(boot_entry)
PHDRS {
    rx PT_LOAD FLAGS(5);
    rw PT_LOAD FLAGS(6);
}
SECTIONS {
    . = 0x100000;
    image_start = .;
    .multiboot : { KEEP(*(.multiboot)) } :rx
    .text : { *(.text.boot) *(.text .text.*) } :rx
    .rodata : { *(.rodata.boot) *(.rodata .rodata.*) } :rx
    . = ALIGN(0x1000);
    .data : { *(.data.boot) *(.data .data.*) } :rw
    image_load_end = .;
    .bss ALIGN(0x1000) (NOLOAD) : { *(.bss.boot) *(.bss .bss.*) *(COMMON) } :rw
    image_bss_end = .;
    ASSERT(image_bss_end < 0x1000000, "fixed guest exceeds its private mapped range")
    /DISCARD/ : { *(.comment .note.GNU-stack .eh_frame .eh_frame_hdr) }
}

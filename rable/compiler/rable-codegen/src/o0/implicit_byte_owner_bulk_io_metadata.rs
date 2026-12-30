use super::*;

pub(super) fn source() -> String {
    Case::Append.source()
        .replace("effects [Alloc]", "effects [Alloc, Io]")
        .replace("let appended: bool = string_try_append(&mut left, &right);", "let appended: bool = string_try_append(&mut left, &right); let sent: bool = io_write_byte(7);")
}

#[test]
fn actual_original_byte_bulk_io_support_pair_metadata_no_link() {
    // This is the already independently proved source used as a rejected
    // mode control. Actual selected source has bounded allocated Append
    // and one write; no UTF8 validation, no cross-product with reads.
    let proof = source_proof(&source());
    let prepared = Prepared::new(&proof).unwrap();
    let needs = &prepared.plan.payload().needs;
    assert!(needs.buffer && !needs.utf8 && needs.bulk && needs.io);
    assert_eq!(
        (prepared.full, prepared.missing, prepared.rows.len()),
        (12, 11, 1032)
    );
    let buffer = crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk).unwrap();
    let io = crate::io_link::compile_runtime().unwrap();
    // Independently decode the actual selected original object's complete
    // state, code, relocation and unwind roles, and each IO callable body.
    bulk_metadata::measure_bulk_only_member(&buffer).unwrap();
    let bodies = pure_io_binding::original_io(&io).unwrap();
    let file = Elf::parse(io.as_slice()).unwrap();
    println!(
        "BULK_IO_ORIGINAL_OBJECT bytes={} sections={} symbols={} funcs={} unwind_bytes={} unwind_relocs={} text_relocs=0 state=0",
        io.len(),
        file.sections().count(),
        file.symbols().count(),
        bodies.len(),
        file.section_by_name(".eh_frame").unwrap().size(),
        file.section_by_name(".eh_frame")
            .unwrap()
            .relocations()
            .count()
    );
    for (name, body) in bodies {
        println!("BULK_IO_ORIGINAL_FUNCTION {name} bytes={}", body.len());
    }
}

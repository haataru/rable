use super::*;

pub(super) fn source() -> String {
    utf8_append_source()
        .replace("effects [Alloc]", "effects [Alloc, Io]")
        .replace("let appended: bool = string_try_append(&mut left, &right);", "let appended: bool = string_try_append(&mut left, &right); let sent: bool = io_write_byte(7);")
}

#[test]
fn actual_original_byte_utf8_append_io_support_pair_metadata_no_link() {
    // Previously exact proved rejected-mode control, selecting all four
    // support needs by source. No read cross-product or increased bounds.
    let proof = source_proof(&source());
    let prepared = Prepared::new(&proof).unwrap();
    let needs = &prepared.plan.payload().needs;
    assert!(needs.buffer && needs.utf8 && needs.bulk && needs.io);
    assert_eq!(
        (prepared.full, prepared.missing, prepared.rows.len()),
        (12, 11, 1032)
    );
    let buffer = crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk).unwrap();
    let io = crate::io_link::compile_runtime().unwrap();
    utf8_io_metadata::measure_pair(&buffer, &io, true);
    let bodies = pure_io_binding::original_io(&io).unwrap();
    assert_eq!(bodies.len(), 2);
}

//! Exercise the ordinary feature-built library (not cfg(test) in codegen).
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget,
};
use rable_codegen::compile_experimental_own_bulk_stream_object as compile;
use rable_logic::{VerifiedBulkStreamLoop, verify_bounded_bulk_stream};
use std::collections::BTreeSet;

const SOURCE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");

fn proof(n: u64) -> VerifiedBulkStreamLoop {
    let source = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
    let plan = rable_mir::bulk_stream_loop::lower_source(&source).unwrap();
    verify_bounded_bulk_stream(&plan).unwrap()
}

#[test]
fn original_bulk_object_has_the_bound_and_bulk_read_wire_not_a_linked_image() {
    // Includes nonfixture bounds and both extremes of the source contract.
    let mut previous = Vec::new();
    for n in [0, 3, 257, 4096] {
        let p = proof(n);
        let object = compile(&p).unwrap();
        let data = object.bytes();
        assert_ne!(data, previous.as_slice());
        previous = data.to_vec();
        object.check_readback(&p, &previous).unwrap();
        assert_eq!(compile(&p).unwrap().bytes(), data);
        let elf = object_reader::File::parse(data).unwrap();
        assert_eq!(elf.kind(), ObjectKind::Relocatable);
        assert_eq!(elf.architecture(), Architecture::X86_64);
        let text = elf.section_by_name(".text").unwrap();
        let body = text.data().unwrap();
        let callers: Vec<_> = elf
            .symbols()
            .filter(|s| s.is_definition() && s.is_global())
            .map(|s| s.name().unwrap())
            .collect();
        assert_eq!(callers, ["rable_main"]);
        let mut imports = BTreeSet::new();
        let mut bulk_calls = 0;
        for (off, reloc) in text.relocations() {
            let RelocationTarget::Symbol(id) = reloc.target() else {
                panic!("unexpected relocation target")
            };
            let target = elf.symbol_by_index(id).unwrap();
            assert!(target.is_undefined());
            let name = target.name().unwrap();
            imports.insert(name);
            bulk_calls += usize::from(name == "rable_buffer_read_stdin");
            let disp = usize::try_from(off).unwrap();
            assert_eq!(&body[disp - 1..disp + 4], &[0xe8, 0, 0, 0, 0]);
            assert_eq!(reloc.addend(), -4);
        }
        assert_eq!(bulk_calls, 1);
        assert_eq!(
            imports,
            [
                "rable_buffer_new",
                "rable_buffer_grow",
                "rable_buffer_len",
                "rable_buffer_cap",
                "rable_buffer_release",
                "rable_buffer_read_stdin",
            ]
            .into()
        );
    }
}

#[test]
fn independently_admitted_proof_or_corrupt_readback_cannot_claim_this_object() {
    let original = proof(23);
    let same_source = proof(23);
    let another = proof(24);
    let object = compile(&original).unwrap();
    assert!(object.check_readback(&same_source, object.bytes()).is_err());
    assert!(object.check_readback(&another, object.bytes()).is_err());
    assert!(
        object
            .check_readback(&original, compile(&another).unwrap().bytes())
            .is_err()
    );
    let data = object.bytes();
    let elf = object_reader::File::parse(data).unwrap();
    for section in [".text", ".rela.text"] {
        let (offset, size) = elf.section_by_name(section).unwrap().file_range().unwrap();
        assert!(size > 0);
        let mut altered = data.to_vec();
        altered[offset as usize] ^= 1;
        assert!(object.check_readback(&original, &altered).is_err());
    }
    assert!(
        object
            .check_readback(&original, &data[..data.len() - 1])
            .is_err()
    );
    object.check_readback(&original, data).unwrap();
}

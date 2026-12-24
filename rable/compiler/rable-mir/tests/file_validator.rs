use rable_mir::byte_buffer::{Exit, LocalType, Op, Operand, lower_source_file};
use rable_mir::file_validator::{
    CORE_BLOCKS, FileValidatorError, FileValidatorInvariant, FileValidatorOp, FileValidatorPlan,
    MAX_PATH_BYTES, check, lower_source,
};

const SOURCE: &str = include_str!("fixtures/byte-buffer/file-validator.rb");
fn lower(s: &str) -> Result<FileValidatorPlan, Vec<rable_syntax::Diagnostic>> {
    lower_source(&rable_syntax::parse(s)?)
}
fn rejects(s: &str) {
    assert!(lower(s).is_err(), "unexpected accepted source: {s}");
}
fn with_path(path: &[u8]) -> String {
    let source = SOURCE.replace(
        "vec_try_reserve(&mut path, 9)",
        &format!("vec_try_reserve(&mut path, {})", path.len()),
    );
    let start = source.find("    let p0: bool").unwrap();
    let end = source.find("    let path_ok: bool").unwrap();
    let mut pushes = String::new();
    for (i, b) in path.iter().enumerate() {
        pushes.push_str(&format!(
            "    let push_{i}: bool = vec_try_push(&mut path, {b});\n    if push_{i} {{ }} else {{ vec_drop(path); return 5; }}\n"
        ));
    }
    format!("{}{}{}", &source[..start], pushes, &source[end..])
}

#[test]
fn actual_source_and_canonical_graph_match_exactly() {
    let plan = lower(SOURCE).unwrap();
    assert_eq!(
        plan,
        FileValidatorPlan::canonical(b"input.txt", 4096).unwrap()
    );
    check(&plan).unwrap();
    assert_eq!(plan.blocks.len(), CORE_BLOCKS + 9);
    assert_eq!(
        plan.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        3
    );
    assert_eq!(
        plan.locals
            .iter()
            .filter(|ty| **ty == LocalType::File)
            .count(),
        1
    );
    let i = &plan.ids;
    assert_eq!(
        plan.blocks[0].exit,
        Exit::Branch {
            condition: Operand::Local(i.path_reserved),
            then_block: CORE_BLOCKS,
            else_block: 2,
        }
    );
    assert_eq!(
        plan.blocks[CORE_BLOCKS].ops,
        vec![FileValidatorOp::Base(Op::Push {
            owner: i.path,
            byte: Operand::U8(b'i'),
            success: i.path_pushes[0],
        })]
    );
    assert_eq!(
        plan.blocks[3].exit,
        Exit::TryOpenReadonly {
            path: i.path,
            file: i.file,
            error: i.error,
            ok_block: 5,
            err_block: 6,
        }
    );
    assert_eq!(plan.blocks[12].exit, Exit::Goto(10));
    assert!(
        plan.blocks[16]
            .ops
            .contains(&FileValidatorOp::Base(Op::FileReadInto {
                file: i.file,
                owner: i.probe,
                requested: Operand::U64(1),
                actual: i.actual,
                status: i.probe_status,
            }))
    );
    assert_eq!(
        plan.blocks[24].ops,
        vec![
            FileValidatorOp::Base(Op::FileClose {
                file: i.file,
                success: i.closed
            }),
            FileValidatorOp::Base(Op::Drop { owner: i.probe }),
            FileValidatorOp::Base(Op::Drop { owner: i.main }),
        ]
    );
    assert_eq!(plan.invariants.len(), 12);
    assert_eq!(plan.postconditions.len(), 2);
}

#[test]
fn bounds_zero_probe_and_literal_path_construction() {
    for bound in [0, 1, 4096] {
        let p = lower(&SOURCE.replace("4096", &bound.to_string())).unwrap();
        assert_eq!(p.limit, bound);
        assert!(p.blocks[16].ops.iter().any(|op| matches!(
            op,
            FileValidatorOp::Base(Op::FileReadInto {
                requested: Operand::U64(1),
                ..
            })
        )));
        check(&p).unwrap();
    }
    rejects(&SOURCE.replace("4096", "4097"));
    for path in [
        &b""[..],
        &b"a"[..],
        &[0, 255][..],
        &[97; MAX_PATH_BYTES][..],
    ] {
        let plan = lower(&with_path(path)).unwrap();
        assert_eq!(plan.path, path);
        assert_eq!(plan.blocks.len(), CORE_BLOCKS + path.len());
        assert_eq!(plan.ids.path_pushes.len(), path.len());
    }
    rejects(&with_path(&[97; MAX_PATH_BYTES + 1]));
    assert_eq!(
        FileValidatorPlan::canonical(&[0; MAX_PATH_BYTES + 1], 0),
        Err(FileValidatorError::PathBound)
    );
    assert_eq!(
        FileValidatorPlan::canonical(b"a", 4097),
        Err(FileValidatorError::Bound)
    );
}

#[test]
fn distinct_renamed_roles_and_exact_clause_order_independence() {
    let renamed = SOURCE
        .replace("reader", "handle")
        .replace("main_bytes", "buffer")
        .replace("path_reserved", "path_alloc_ok")
        .replace("probe_status", "probe_result");
    assert_eq!(lower(&renamed).unwrap(), lower(SOURCE).unwrap());
    let a = "invariant { total <= 4096 }";
    let b = "invariant { proof_file_live_readonly(&reader) }";
    let reordered = SOURCE
        .replace(a, "@CHANGE@")
        .replace(b, a)
        .replace("@CHANGE@", b);
    assert_eq!(lower(&reordered).unwrap(), lower(SOURCE).unwrap());
    let a = "ensures { result == proof_file_validator_exit() }";
    let b = "ensures { proof_file_all_resources_closed() }";
    let reordered = SOURCE
        .replace(a, "@CHANGE@")
        .replace(b, a)
        .replace("@CHANGE@", b);
    assert_eq!(lower(&reordered).unwrap(), lower(SOURCE).unwrap());
}

#[test]
fn path_construction_and_result_match_are_not_substituted() {
    for s in [
        SOURCE.replace(
            "vec_try_reserve(&mut path, 9)",
            "vec_try_reserve(&mut path, 8)",
        ),
        SOURCE.replace(
            "vec_try_push(&mut path, 105)",
            "vec_try_push(&mut path, 256)",
        ),
        SOURCE.replace("if p1 { } else", "if p0 { } else"),
        SOURCE.replace(
            "if p1 { } else { vec_drop(path); return 5; }",
            "if p1 { } else { return 5; }",
        ),
        SOURCE.replace(
            "if path_ok { } else { vec_drop(path); return 6; }",
            "if path_ok { } else { vec_drop(path); return 5; }",
        ),
        SOURCE.replace("file_open_readonly(&path)", "file_open_readonly(&mut path)"),
        SOURCE.replace("match opened {", "let extra:bool=true; match opened {"),
        SOURCE.replace(
            "Result::<File, u8>::Err(code)",
            "Result::<File, u8>::Ok(code)",
        ),
        SOURCE.replace(
            "Result::<File, u8>::Err(code)",
            "Result::<u8, File>::Err(code)",
        ),
        SOURCE.replace(
            "let mut reader: File = f;",
            "let mut reader: File = reader;",
        ),
        SOURCE.replace(
            "let mut reader: File = f;",
            "let mut reader: File = f; let again: File = f;",
        ),
        SOURCE.replace("file_read_into(&mut reader", "file_read_into(&mut f"),
        SOURCE.replace("let mut reader: File = f;", "let reader: File = f;"),
    ] {
        rejects(&s);
    }
}
#[test]
fn loop_probe_and_cleanup_mutations_are_rejected() {
    for s in [
        SOURCE.replace("total < 4096", "total <= 4096"),
        SOURCE.replace(
            "let requested: u64 = 4096 - total",
            "let requested: u64 = 4096",
        ),
        SOURCE.replace("total = total + actual", "total = total + requested"),
        SOURCE.replace(
            "let got_data: bool = status == 0",
            "let got_data: bool = status == 1",
        ),
        SOURCE.replace(
            "let main_eof: bool = status == 1",
            "let main_eof: bool = status == 2",
        ),
        SOURCE.replace("break;", "continue;"),
        SOURCE.replace(
            "let full: bool = total == 4096",
            "let full: bool = total == 0",
        ),
        SOURCE.replace(
            "&mut probe,\n                                                              1",
            "&mut main_bytes,\n                                                              1",
        ),
        SOURCE.replace(
            "&mut probe,\n                                                              1",
            "&mut probe,\n                                                              0",
        ),
        SOURCE.replace(
            "let probe_data: bool = probe_status == 0",
            "let probe_data: bool = status == 0",
        ),
        SOURCE.replace(
            "let probe_eof: bool = probe_status == 1",
            "let probe_eof: bool = probe_status == 2",
        ),
        SOURCE.replace("vec_utf8_valid(&main_bytes)", "vec_utf8_valid(&probe)"),
        SOURCE.replace("if complete {", "if probe_reserved {"),
        SOURCE.replace(
            "if valid { primary = 0; } else { primary = 1; }",
            "if valid { primary = 1; } else { primary = 0; }",
        ),
        SOURCE.replace("primary = 4;", "primary = 1;"),
        SOURCE.replace("vec_drop(probe);", ""),
        SOURCE.replace("if closed { return primary; }", "if closed { return 5; }"),
        SOURCE.replace(
            "if denied_closed { return 5; }",
            "if denied_closed { return 7; }",
        ),
        SOURCE.replace("return 7;", "return 2;"),
        SOURCE.replace(
            "vec_drop(path);\n            return 3;",
            "vec_drop(path); let closed:bool=file_close(reader);\n            return 3;",
        ),
    ] {
        assert_ne!(s, SOURCE, "mutation must change actual source");
        rejects(&s);
    }
}
#[test]
fn exact_invariants_effects_and_postconditions_required() {
    for s in [
        SOURCE.replace("invariant { proof_file_live_readonly(&reader) }", ""),
        SOURCE.replace(
            "proof_file_live_readonly(&reader)",
            "proof_file_live_readonly(&probe)",
        ),
        SOURCE.replace("proof_file_live_readonly(&reader)", "!complete"),
        SOURCE.replace(
            "proof_file_matches_main_prefix(&reader, &main_bytes)",
            "proof_file_matches_main_prefix(&reader, &probe)",
        ),
        SOURCE.replace("proof_cap(&probe) == 1", "proof_cap(&probe) == 2"),
        SOURCE.replace(
            "proof_file_read_attempts(&reader) <= total",
            "proof_file_read_attempts(&reader) <= 4096",
        ),
        SOURCE.replace("decreases { 4096 - total }", "decreases { 4096 }"),
        SOURCE.replace("result == proof_file_validator_exit()", "result <= 7"),
        SOURCE.replace("ensures { proof_file_all_resources_closed() }", ""),
        SOURCE.replace("effects [Alloc, Io]", "effects [Alloc]"),
        SOURCE.replace("#[verified]", "#[verified]\n#[total]"),
    ] {
        rejects(&s);
    }
}
#[test]
fn forged_metadata_and_graph_rejected_before_proof_or_codegen() {
    let p = lower(SOURCE).unwrap();
    let mut bad = p.clone();
    bad.ids.file = bad.ids.main;
    assert_eq!(check(&bad), Err(FileValidatorError::Locals));
    let mut bad = p.clone();
    bad.locals[bad.ids.file] = LocalType::Owner;
    assert_eq!(check(&bad), Err(FileValidatorError::Locals));
    let mut bad = p.clone();
    bad.path[0] = 0;
    assert_eq!(check(&bad), Err(FileValidatorError::Graph));
    let mut bad = p.clone();
    bad.cutpoint.back_edge = 13;
    assert_eq!(check(&bad), Err(FileValidatorError::Cutpoint));
    let mut bad = p.clone();
    bad.blocks[12].exit = Exit::Goto(13);
    assert_eq!(check(&bad), Err(FileValidatorError::Graph));
    let mut bad = p.clone();
    bad.blocks[16].ops[0] = FileValidatorOp::Base(Op::FileReadInto {
        file: p.ids.file,
        owner: p.ids.main,
        requested: Operand::U64(1),
        actual: p.ids.actual,
        status: p.ids.probe_status,
    });
    assert_eq!(check(&bad), Err(FileValidatorError::Graph));
    let mut bad = p.clone();
    bad.invariants[0] = FileValidatorInvariant::TotalBound {
        total: p.ids.total,
        limit: 4097,
    };
    assert_eq!(check(&bad), Err(FileValidatorError::Invariants));
    let mut bad = p.clone();
    bad.variant.limit = 0;
    assert_eq!(check(&bad), Err(FileValidatorError::Variant));
    let mut bad = p.clone();
    bad.postconditions.pop();
    assert_eq!(check(&bad), Err(FileValidatorError::Postconditions));
    let mut bad = p;
    bad.effects = [rable_syntax::Effect::Alloc, rable_syntax::Effect::Alloc];
    assert_eq!(check(&bad), Err(FileValidatorError::Effects));
}
#[test]
fn old_profile_source_routes_still_reject_validator() {
    let ast = rable_syntax::parse(SOURCE).unwrap();
    assert!(lower_source_file(&ast).is_err());
    assert!(rable_mir::stream_loop::lower_source(&ast).is_err());
    assert!(rable_mir::bulk_stream_loop::lower_source(&ast).is_err());
}

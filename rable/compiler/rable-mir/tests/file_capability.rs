use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, Op, Operand, check_file, check_multi,
    lower_source_file, lower_source_multi,
};

const SOURCE: &str = include_str!("fixtures/byte-buffer/file-read.rb");

fn lower(s: &str) -> Result<(BufferFunction, Vec<Option<Operand>>), Vec<rable_syntax::Diagnostic>> {
    lower_source_file(&rable_syntax::parse(s)?)
}
fn rejects(s: &str, message: &str) {
    let d = lower(s).expect_err(s);
    assert!(
        d[0].message.contains(message),
        "expected {message}, got {:?}",
        d[0]
    );
}
fn wrap(body: &str) -> String {
    format!(
        "#[verified] fn main() effects [Alloc,Io] ensures {{true}} {{ let mut path:Vec<u8>=vec_empty::<u8>(); {body} return; }}"
    )
}
const ARMS: &str =
    "Result::<File,u8>::Ok(f)=>{let closed:bool=file_close(f);},Result::<File,u8>::Err(e)=>{}";

#[test]
fn separate_file_slot_and_exact_source_edges() {
    let (f, returns) = lower(SOURCE).unwrap();
    assert_eq!(returns.len(), 7);
    assert_eq!(
        f.locals.iter().filter(|ty| **ty == LocalType::File).count(),
        1
    );
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        2
    );
    let Exit::TryOpenReadonly {
        path,
        file,
        error,
        ok_block,
        err_block,
    } = f
        .blocks
        .iter()
        .find(|b| matches!(b.exit, Exit::TryOpenReadonly { .. }))
        .unwrap()
        .exit
    else {
        unreachable!()
    };
    assert_eq!(f.locals[path], LocalType::Owner);
    assert_eq!(f.locals[file], LocalType::File);
    assert_eq!(f.locals[error], LocalType::U8);
    assert_ne!(ok_block, err_block);
    assert!(f.blocks[ok_block].ops.contains(&Op::Drop { owner: path }));
    assert!(f.blocks[err_block].ops.contains(&Op::Drop { owner: path }));
    assert!(f.blocks.iter().flat_map(|b| &b.ops).any(|op| matches!(
        op, Op::FileReadInto {file: id, owner, requested: Operand::U64(1), actual, status}
        if *id == file && f.locals[*owner] == LocalType::Owner && f.locals[*actual] == LocalType::U64 && f.locals[*status] == LocalType::U8
    )));
    check_file(&f).unwrap();
    assert!(check_multi(&f).is_err());
    assert!(lower_source_multi(&rable_syntax::parse(SOURCE).unwrap()).is_err());
}

#[test]
fn immediate_direct_and_reversed_results_match_identically() {
    let a = wrap(&format!(
        "let r:Result<File,u8>=file_open_readonly(&path); match r {{ {ARMS} }} vec_drop(path);"
    ));
    let b = wrap(&format!(
        "match file_open_readonly(&path) {{ {ARMS} }} vec_drop(path);"
    ));
    let c = wrap(
        "match file_open_readonly(&path) { Result::<File,u8>::Err(e)=>{},Result::<File,u8>::Ok(f)=>{let closed:bool=file_close(f);} } vec_drop(path);",
    );
    assert_eq!(lower(&a).unwrap(), lower(&b).unwrap());
    assert_eq!(lower(&a).unwrap(), lower(&c).unwrap());
}

#[test]
fn source_rejects_bad_file_ownership_and_wrong_result() {
    rejects(
        &SOURCE.replace(
            "file_close(reader);\n            vec_drop(bytes);",
            "true;\n            vec_drop(bytes);",
        ),
        "LiveFileAtReturn",
    );
    rejects(
        &SOURCE.replace(
            "let mut reader: File = f;",
            "let mut reader: File = f; let copy:File=f;",
        ),
        "UseAfterMove",
    );
    rejects(
        &SOURCE.replace("let mut reader: File = f;", "let reader: File = f;"),
        "mutable File",
    );
    rejects(
        &SOURCE.replace("file_read_into(&mut reader", "file_read_into(&reader"),
        "expected &mut",
    );
    rejects(
        &SOURCE.replace("1, &mut actual", "0, &mut actual"),
        "InvalidFileRequest",
    );
    rejects(
        &SOURCE.replace("1, &mut actual", "actual, &mut actual"),
        "AliasedReadOutputs",
    );
    rejects(
        &SOURCE.replace("let mut actual: u64", "let actual: u64"),
        "mutable u64",
    );
    rejects(
        &SOURCE.replace(
            "file_close(reader);\n            vec_drop(bytes);",
            "file_close(reader); let again:bool=file_close(reader);\n            vec_drop(bytes);",
        ),
        "ClosedStorage",
    );
    rejects(
        &SOURCE.replace(
            "Result::<File,u8>::Err(code)",
            "Result::<u8,File>::Err(code)",
        ),
        "exact Result",
    );
    rejects(
        &SOURCE.replace(
            "Result::<File,u8>::Err(code)",
            "Result::<File,u8>::Ok(code)",
        ),
        "duplicate owning Result",
    );
    rejects(
        &SOURCE.replace("file_open_readonly(&path)", "file_open_readonly(&mut path)"),
        "shared borrow",
    );
    rejects(
        &SOURCE.replace(
            "let opened:Result<File,u8>",
            "let mut opened:Result<File,u8>",
        ),
        "immutable Result",
    );
    rejects(
        &SOURCE.replace("match opened {", "let x:bool=true; match opened {"),
        "immediate consuming match",
    );
    rejects(
        &SOURCE.replace(
            "let mut reader: File = f;",
            "let mut reader: File = f; let x:File=opened;",
        ),
        "UseAfterMove",
    );
}

#[test]
fn source_requires_open_profile_effects_and_no_second_read_or_open() {
    rejects(
        &SOURCE.replace("[Alloc, Io]", "[Alloc]"),
        "declared effects",
    );
    rejects(&SOURCE.replace("let status: u8 = file_read_into", "let second:u8=file_read_into(&mut reader,&mut bytes,1,&mut actual); let status: u8 = file_read_into"), "FileOperationCount");
    rejects(
        &wrap(&format!(
            "match file_open_readonly(&path) {{ {ARMS} }} match file_open_readonly(&path) {{ {ARMS} }} vec_drop(path);"
        )),
        "one open site",
    );
    rejects(
        &wrap(&format!(
            "for i:u64 in 0..0 {{match file_open_readonly(&path) {{ {ARMS} }}}} vec_drop(path);"
        )),
        "outside ranges",
    );
    rejects(
        &wrap(&format!(
            "match file_open_readonly(&path) {{ {ARMS} }} let byte:u8=1; let success:bool=io_write_byte(byte); vec_drop(path);"
        )),
        "FileProfile",
    );
}

fn raw() -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::File,
            LocalType::U8,
            LocalType::Bool,
        ],
        params: vec![],
        return_type: Some(LocalType::U8),
        entry: 0,
        blocks: vec![
            Block {
                ops: vec![Op::Empty { owner: 0 }],
                exit: Exit::TryOpenReadonly {
                    path: 0,
                    file: 1,
                    error: 2,
                    ok_block: 1,
                    err_block: 2,
                },
            },
            Block {
                ops: vec![
                    Op::FileClose {
                        file: 1,
                        success: 3,
                    },
                    Op::Drop { owner: 0 },
                ],
                exit: Exit::Return(Some(Operand::U8(0))),
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Return(Some(Operand::Local(2))),
            },
        ],
    }
}

#[test]
fn raw_file_invalid_edge_cleanup_and_payload() {
    let f = raw();
    check_file(&f).unwrap();
    assert!(check_multi(&f).is_err());
    let mut bad = f.clone();
    bad.blocks[1].ops.remove(0);
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::LiveFileAtReturn);
    let mut bad = f.clone();
    bad.blocks[2].ops.insert(
        0,
        Op::FileClose {
            file: 1,
            success: 3,
        },
    );
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileNotLive);
    let mut bad = f.clone();
    bad.blocks[1].exit = Exit::Return(Some(Operand::Local(2)));
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::UninitializedScalar
    );
    let mut bad = f.clone();
    bad.blocks[0].ops.push(Op::Assign {
        dest: 2,
        value: Operand::U8(1),
    });
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::FileErrorPayloadWrite
    );
    let mut bad = f.clone();
    bad.blocks[0].exit = Exit::TryOpenReadonly {
        path: 0,
        file: 1,
        error: 2,
        ok_block: 1,
        err_block: 1,
    };
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::AliasedSuccessors
    );
    let mut bad = f.clone();
    bad.blocks[1].ops.insert(
        1,
        Op::FileClose {
            file: 1,
            success: 3,
        },
    );
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileNotLive);
    let mut bad = f.clone();
    bad.blocks[1].ops.insert(0, Op::Drop { owner: 1 });
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.locals.push(LocalType::File);
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileCount);
    let mut bad = f.clone();
    bad.blocks[2].exit = Exit::Goto(0);
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileCycle);
}

#[test]
fn raw_file_join_requires_matching_live_sets_and_no_scalar_file() {
    let mut f = raw();
    f.blocks[1].ops.remove(0); // Keep the File live on Ok.
    f.blocks[1].exit = Exit::Goto(3);
    f.blocks[2].exit = Exit::Goto(3);
    f.blocks.push(Block {
        ops: vec![],
        exit: Exit::Return(Some(Operand::U8(0))),
    });
    assert_eq!(check_file(&f).unwrap_err().issue, Issue::FileJoin);
    let mut f = raw();
    f.blocks[1].ops.push(Op::Assign {
        dest: 2,
        value: Operand::Local(1),
    });
    assert_eq!(check_file(&f).unwrap_err().issue, Issue::OwnerOperand);
}

#[test]
fn raw_read_checks_both_domains_outputs_and_definite_initialization() {
    // Reuse the path owner for the read: open owns no path loan after return.
    // These are structural checks only; exact request==1 and spare capacity
    // are separate proof obligations.
    let mut f = raw();
    let actual = f.locals.len();
    f.locals.push(LocalType::U64);
    let status = f.locals.len();
    f.locals.push(LocalType::U8);
    let request = f.locals.len();
    f.locals.push(LocalType::U64);
    let read = Op::FileReadInto {
        file: 1,
        owner: 0,
        requested: Operand::Local(request),
        actual,
        status,
    };
    f.blocks[1].ops.splice(
        0..0,
        [
            Op::Assign {
                dest: actual,
                value: Operand::U64(0),
            },
            Op::Assign {
                dest: request,
                value: Operand::U64(1),
            },
            read.clone(),
        ],
    );
    check_file(&f).unwrap();
    // The structural checker intentionally does not prove spare capacity.
    // Changing the positive literal is not a proof of admissibility.
    let mut bad = f.clone();
    bad.blocks[1].ops[2] = Op::FileReadInto {
        file: 1,
        owner: 0,
        requested: Operand::U64(2),
        actual,
        status,
    };
    check_file(&bad).unwrap();

    let mut bad = f.clone();
    bad.blocks[1].ops.remove(0);
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::UninitializedScalar
    );
    let mut bad = f.clone();
    bad.blocks[1].ops.remove(1);
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::UninitializedScalar
    );
    let mut bad = f.clone();
    bad.blocks[1].ops[2] = Op::FileReadInto {
        file: 0,
        owner: 0,
        requested: Operand::U64(1),
        actual,
        status,
    };
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.blocks[1].ops[2] = Op::FileReadInto {
        file: 1,
        owner: 1,
        requested: Operand::U64(1),
        actual,
        status,
    };
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.blocks[1].ops[2] = Op::FileReadInto {
        file: 1,
        owner: 0,
        requested: Operand::U64(1),
        actual: status,
        status,
    };
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.blocks[1].ops[2] = Op::FileReadInto {
        file: 1,
        owner: 0,
        requested: Operand::U64(1),
        actual,
        status: 2,
    };
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::FileErrorPayloadWrite
    );
    let mut bad = f.clone();
    bad.blocks[1].ops.insert(2, Op::IntoText { owner: 0 });
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongOwnerKind);
    let mut bad = f.clone();
    bad.blocks[1].ops.swap(2, 3); // close before read
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileNotLive);
    let mut bad = f.clone();
    bad.blocks[1].ops.remove(2);
    // Err initializes only a scalar code, not a File, even if a path is live.
    bad.blocks[2].ops.splice(
        0..0,
        [
            Op::Assign {
                dest: actual,
                value: Operand::U64(0),
            },
            Op::Assign {
                dest: request,
                value: Operand::U64(1),
            },
            read,
        ],
    );
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileNotLive);
}

#[test]
fn file_slots_and_error_payload_are_not_scalar_or_buffer_parameters() {
    let f = raw();
    let mut bad = f.clone();
    bad.return_type = Some(LocalType::File);
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::InvalidReturn);
    for id in [0, 1, 2, 3] {
        let mut bad = f.clone();
        bad.params.push(id);
        assert_eq!(check_file(&bad).unwrap_err().issue, Issue::InvalidParameter);
    }
    let mut bad = f.clone();
    bad.blocks[0].exit = Exit::TryOpenReadonly {
        path: 1,
        file: 1,
        error: 2,
        ok_block: 1,
        err_block: 2,
    };
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.blocks[0].exit = Exit::TryOpenReadonly {
        path: 0,
        file: 1,
        error: 3,
        ok_block: 1,
        err_block: 2,
    };
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.blocks[0].exit = Exit::TryOpenReadonly {
        path: 0,
        file: 1,
        error: 2,
        ok_block: 1,
        err_block: 3,
    };
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::InvalidSuccessor);
    let mut bad = f.clone();
    bad.blocks[0].ops.push(Op::Drop { owner: 0 });
    assert!(matches!(
        check_file(&bad).unwrap_err().issue,
        Issue::Ownership(_)
    ));
}

#[test]
fn unreachable_blocks_do_not_bypass_file_profile_preflight() {
    let f = raw();
    let unreachable_return = Exit::Return(Some(Operand::U8(0)));
    let mut bad = f.clone();
    bad.blocks.push(Block {
        ops: vec![Op::PathValid { path: 1, dest: 3 }],
        exit: unreachable_return.clone(),
    });
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::WrongType);
    let mut bad = f.clone();
    bad.blocks.push(Block {
        ops: vec![Op::Assign {
            dest: 2,
            value: Operand::U8(3),
        }],
        exit: unreachable_return.clone(),
    });
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::FileErrorPayloadWrite
    );
    let mut bad = f.clone();
    bad.blocks.push(Block {
        ops: vec![],
        exit: bad.blocks[0].exit.clone(),
    });
    assert_eq!(
        check_file(&bad).unwrap_err().issue,
        Issue::FileOperationCount
    );
    let mut bad = f.clone();
    bad.blocks.push(Block {
        ops: vec![],
        exit: Exit::Goto(3),
    });
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileCycle);
    let mut bad = f;
    bad.blocks.push(Block {
        ops: vec![Op::WriteStdoutByte {
            byte: Operand::U8(0),
            success: 3,
        }],
        exit: unreachable_return,
    });
    assert_eq!(check_file(&bad).unwrap_err().issue, Issue::FileProfile);
}

#[test]
fn other_resource_profiles_cannot_admit_file_operations() {
    use rable_mir::bulk_stream_loop::{self, BulkStreamOp, BulkStreamPlan};
    use rable_mir::byte_buffer::check;
    use rable_mir::stream_loop::{self, StreamLoopPlan, StreamOp};

    // PathValid is still a File-profile operation, even without File locals.
    let f = BufferFunction {
        locals: vec![LocalType::Owner, LocalType::Bool],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![Block {
            ops: vec![
                Op::Empty { owner: 0 },
                Op::PathValid { path: 0, dest: 1 },
                Op::Drop { owner: 0 },
            ],
            exit: Exit::Return(None),
        }],
    };
    assert_eq!(check(&f).unwrap_err().issue, Issue::FileProfile);
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::FileProfile);

    let file_exit = Exit::TryOpenReadonly {
        path: 0,
        file: 1,
        error: 2,
        ok_block: 3,
        err_block: 4,
    };
    let valid_path = Op::PathValid { path: 0, dest: 1 };
    let mut scalar = StreamLoopPlan::canonical(2).unwrap();
    scalar.blocks[2].exit = file_exit.clone();
    assert!(stream_loop::check(&scalar).is_err());
    let mut scalar = StreamLoopPlan::canonical(2).unwrap();
    scalar.blocks[2]
        .ops
        .push(StreamOp::Buffer(valid_path.clone()));
    assert!(stream_loop::check(&scalar).is_err());
    let mut bulk = BulkStreamPlan::canonical(2).unwrap();
    bulk.blocks[2].exit = file_exit;
    assert!(bulk_stream_loop::check(&bulk).is_err());
    let mut bulk = BulkStreamPlan::canonical(2).unwrap();
    bulk.blocks[2]
        .ops
        .push(BulkStreamOp::Base(StreamOp::Buffer(valid_path)));
    assert!(bulk_stream_loop::check(&bulk).is_err());
}

#[test]
fn source_file_branch_liveness_and_text_path_borrow() {
    let source = wrap(
        "let text:String=string_from_verified_utf8(path); let valid:bool=file_path_valid(&text); match file_open_readonly(&text) { Result::<File,u8>::Ok(f)=>{if valid {let moved:File=f; let closed:bool=file_close(moved);} else {let closed:bool=file_close(f);} }, Result::<File,u8>::Err(f)=>{let code:u8=f;} } string_drop(text);",
    );
    lower(&source).unwrap();
    rejects(
        &source.replace("let closed:bool=file_close(f);", "let closed:bool=true;"),
        "FileJoin",
    );
    rejects(
        &source.replace(
            "string_drop(text);",
            "let stale:bool=file_close(f); string_drop(text);",
        ),
        "unknown local",
    );
    rejects(
        &source.replace("let code:u8=f;", "let wrong:File=f;"),
        "expected direct File",
    );
    rejects(
        &source.replace(
            "file_open_readonly(&text)",
            "file_open_readonly(&text, &text)",
        ),
        "one path argument",
    );
    rejects(
        &source.replace("file_path_valid(&text)", "file_path_valid(text)"),
        "shared borrow",
    );
    rejects(
        &source.replace("let closed:bool=file_close(moved);", "vec_drop(moved);"),
        "owner type mismatch",
    );
}

#[test]
fn source_file_and_buffer_declaration_limits_are_independent() {
    let body = format!(
        "let mut a:Vec<u8>=vec_empty::<u8>(); let mut b:Vec<u8>=vec_empty::<u8>(); let mut c:Vec<u8>=vec_empty::<u8>(); match file_open_readonly(&path) {{ {ARMS} }} vec_drop(path); vec_drop(a); vec_drop(b); vec_drop(c);"
    );
    let (f, _) = lower(&wrap(&body)).unwrap();
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        4
    );
    assert_eq!(
        f.locals.iter().filter(|ty| **ty == LocalType::File).count(),
        1
    );
    let bad = body.replace(
        "vec_drop(c);",
        "vec_drop(c); let mut extra:Vec<u8>=vec_empty::<u8>(); vec_drop(extra);",
    );
    rejects(&wrap(&bad), "at most four");
}

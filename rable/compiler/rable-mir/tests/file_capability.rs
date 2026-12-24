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

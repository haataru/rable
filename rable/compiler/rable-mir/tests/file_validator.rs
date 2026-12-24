use rable_mir::byte_buffer::{Exit, LocalType, Op, Operand, lower_source_file};
use rable_mir::file_validator::{
    CORE_BLOCKS, FileValidatorError, FileValidatorInvariant, FileValidatorOp, FileValidatorPlan,
    MAX_PATH_BYTES, MAX_VALIDATOR_BYTES, check, lower_source,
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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct StructuralState {
    resources: std::collections::BTreeSet<usize>,
    initialized: std::collections::BTreeSet<usize>,
}

impl StructuralState {
    fn read(&self, p: &FileValidatorPlan, op: Operand) -> LocalType {
        match op {
            Operand::Local(id) => {
                let t = p.locals[id];
                assert!(!matches!(t, LocalType::Owner | LocalType::File));
                assert!(
                    self.initialized.contains(&id),
                    "scalar {id} not definitely initialized"
                );
                t
            }
            Operand::U8(_) => LocalType::U8,
            Operand::U64(_) => LocalType::U64,
            Operand::Bool(_) => LocalType::Bool,
        }
    }
    fn scalar(&mut self, p: &FileValidatorPlan, id: usize, t: LocalType) {
        assert_eq!(p.locals[id], t);
        assert!(!matches!(t, LocalType::Owner | LocalType::File));
        self.initialized.insert(id);
    }
    fn live(&self, p: &FileValidatorPlan, id: usize, t: LocalType) {
        assert_eq!(p.locals[id], t);
        assert!(self.resources.contains(&id), "resource {id} not live");
    }
    fn acquire(&mut self, p: &FileValidatorPlan, id: usize, t: LocalType) {
        assert_eq!(p.locals[id], t);
        assert!(self.resources.insert(id), "duplicate resource {id}");
    }
    fn consume(&mut self, p: &FileValidatorPlan, id: usize, t: LocalType) {
        self.live(p, id, t);
        assert!(self.resources.remove(&id));
    }
    fn step(&mut self, p: &FileValidatorPlan, op: &FileValidatorOp) {
        use FileValidatorOp::*;
        match *op {
            Base(Op::Empty { owner }) => self.acquire(p, owner, LocalType::Owner),
            Base(Op::ReserveTo {
                owner,
                capacity,
                success,
            }) => {
                self.live(p, owner, LocalType::Owner);
                assert_eq!(self.read(p, capacity), LocalType::U64);
                self.scalar(p, success, LocalType::Bool);
            }
            Base(Op::Push {
                owner,
                byte,
                success,
            }) => {
                self.live(p, owner, LocalType::Owner);
                assert_eq!(self.read(p, byte), LocalType::U8);
                self.scalar(p, success, LocalType::Bool);
            }
            Base(Op::PathValid { path: owner, dest }) | Base(Op::Utf8Valid { owner, dest }) => {
                self.live(p, owner, LocalType::Owner);
                self.scalar(p, dest, LocalType::Bool);
            }
            Base(Op::Assign { dest, value }) => {
                let t = self.read(p, value);
                self.scalar(p, dest, t);
            }
            Base(Op::Eq { dest, left, right }) => {
                assert_eq!(self.read(p, left), self.read(p, right));
                self.scalar(p, dest, LocalType::Bool);
            }
            Base(Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            }) => {
                self.live(p, file, LocalType::File);
                self.live(p, owner, LocalType::Owner);
                assert_eq!(self.read(p, requested), LocalType::U64);
                assert_eq!(self.read(p, Operand::Local(actual)), LocalType::U64);
                self.scalar(p, actual, LocalType::U64);
                self.scalar(p, status, LocalType::U8);
            }
            Base(Op::FileClose { file, success }) => {
                self.consume(p, file, LocalType::File);
                self.scalar(p, success, LocalType::Bool);
            }
            Base(Op::Drop { owner }) => self.consume(p, owner, LocalType::Owner),
            LtU64 { dest, left, right }
            | CheckedAddU64 { dest, left, right }
            | CheckedSubU64 { dest, left, right } => {
                assert_eq!(self.read(p, left), LocalType::U64);
                assert_eq!(self.read(p, right), LocalType::U64);
                self.scalar(
                    p,
                    dest,
                    if matches!(op, LtU64 { .. }) {
                        LocalType::Bool
                    } else {
                        LocalType::U64
                    },
                );
            }
            Base(_) => panic!("operation outside independent structural validator audit: {op:?}"),
        }
    }
}

// Independently traverse the generated graph, including both structural
// successors even for constant conditions and the actual back edge. No
// contents/arithmetical facts, path-valid test result or host status assumed.
fn audit_graph_state(p: &FileValidatorPlan) {
    use std::collections::VecDeque;
    let mut incoming = vec![None; p.blocks.len()];
    let mut queue = VecDeque::from([0]);
    incoming[0] = Some(StructuralState::default());
    let mut returns = std::collections::BTreeSet::new();
    while let Some(block) = queue.pop_front() {
        let mut state = incoming[block].clone().unwrap();
        for op in &p.blocks[block].ops {
            state.step(p, op);
        }
        let edges = match p.blocks[block].exit {
            Exit::Goto(next) => vec![(next, state)],
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                assert_eq!(state.read(p, condition), LocalType::Bool);
                assert_ne!(then_block, else_block);
                vec![(then_block, state.clone()), (else_block, state)]
            }
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => {
                state.live(p, path, LocalType::Owner);
                assert!(!state.initialized.contains(&error));
                let mut ok = state.clone();
                ok.acquire(p, file, LocalType::File);
                state.scalar(p, error, LocalType::U8);
                assert_ne!(ok_block, err_block);
                vec![(ok_block, ok), (err_block, state)]
            }
            Exit::Return(value) => {
                assert!(
                    state.resources.is_empty(),
                    "live resource at return block {block}"
                );
                assert_eq!(state.read(p, value.expect("scalar return")), LocalType::U8);
                returns.insert(block);
                vec![]
            }
            Exit::TryIntoText { .. } => {
                panic!("unexpected linear UTF-8 conversion in file profile")
            }
        };
        for (next, state) in edges {
            match &mut incoming[next] {
                Some(previous) => {
                    assert_eq!(
                        previous.resources, state.resources,
                        "resource-state mismatch at join {next}"
                    );
                    let before = previous.initialized.len();
                    previous
                        .initialized
                        .retain(|id| state.initialized.contains(id));
                    if previous.initialized.len() != before {
                        queue.push_back(next);
                    }
                }
                empty @ None => {
                    *empty = Some(state);
                    queue.push_back(next);
                }
            }
        }
    }
    assert!(
        incoming.iter().all(Option::is_some),
        "canonical graph contains structural dead block"
    );
    assert_eq!(
        returns.into_iter().collect::<Vec<_>>(),
        vec![2, 4, 6, 25, 26, 27]
    );
}
#[test]
fn independent_state_flow_all_path_lengths_and_bounds() {
    for len in 0..=MAX_PATH_BYTES {
        for bound in [0, 1, MAX_VALIDATOR_BYTES] {
            let path = vec![0; len];
            let p = FileValidatorPlan::canonical(&path, bound).unwrap();
            audit_graph_state(&p);
        }
    }
}
#[test]
fn consuming_match_arm_order_independent_and_extra_scope_effects_rejected() {
    let mut ast = rable_syntax::parse(SOURCE).unwrap();
    let stmt = ast.functions[0].body.last_mut().unwrap();
    let rable_syntax::StmtKind::Match { arms, .. } = &mut stmt.kind else {
        panic!("expected exhaustive match")
    };
    arms.swap(0, 1);
    assert_eq!(lower_source(&ast).unwrap(), lower(SOURCE).unwrap());
    for src in [
        SOURCE.replace(
            "let mut main_bytes: Vec<u8> = vec_empty::<u8>();",
            "let mut main_bytes: Vec<u8> = path;",
        ),
        SOURCE.replace(
            "let mut probe: Vec<u8> = vec_empty::<u8>();",
            "let mut probe: Vec<u8> = main_bytes;",
        ),
        SOURCE.replace(
            "let path_ok: bool = file_path_valid(&path);",
            "let path_ok: bool = file_path_valid(&path); let extra:bool=true;",
        ),
        SOURCE.replace(
            "let mut reader: File = f;",
            "let mut reader: File = f; let returned:bool=file_close(reader);",
        ),
        SOURCE.replace(
            "let probe_status: u8 = file_read_into(&mut reader, &mut probe,",
            "let probe_status: u8 = file_read_into(&mut f, &mut probe,",
        ),
        SOURCE.replace(
            "let closed: bool = file_close(reader);",
            "let closed: bool = file_close(reader); let again:bool=file_close(reader);",
        ),
        SOURCE.replace(
            "proof_file_read_bytes(&reader) == total",
            "proof_file_read_bytes(&reader) >= total",
        ),
        SOURCE.replace(
            "let probe_reserved: bool = vec_try_reserve(&mut probe, 1);",
            "let probe_reserved: bool = vec_try_reserve(&mut probe, 2);",
        ),
    ] {
        assert_ne!(src, SOURCE);
        rejects(&src);
    }
}

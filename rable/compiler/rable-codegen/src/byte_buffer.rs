//! Closed, acyclic, bounded multi-owner byte-buffer CFG lowering.
//! Structural checking alone is not public native admission.
use super::{buffer_link, io_link, *};
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, condcodes::IntCC, types::I64};
use cranelift_frontend::Variable;
use rable_mir::ownership::byte_buffer::{self, BufferFunction, Exit, Op, Operand};

const TRAP: TrapCode = TrapCode::unwrap_user(1);

mod bulk_stream_lower;
mod stream_lower;

mod file_acquisition_lower;
mod file_prefix_composite_fixture;
pub use file_prefix_composite_fixture::{FilePrefixArtifactReport, build_file_prefix_elf};
#[cfg(all(test, feature = "own-o0-prefix-model"))]
pub use file_prefix_composite_fixture::{
    OwnO0FilePrefixLinkedArtifact, OwnO0FilePrefixModelReport,
    compile_experimental_own_file_prefix_linked, verify_experimental_own_file_prefix_model,
};
mod file_fold_fixture;
pub use file_fold_fixture::{
    FileFoldArtifactReport, FileFoldReportArtifact, build_file_fold_elf, build_file_report_elf,
};
#[cfg(test)]
pub(crate) use file_fold_fixture::{compare_own_fold_report, compare_own_fold_trace};
#[cfg(test)]
mod file_validator_fixture;

fn edges(exit: &Exit) -> impl Iterator<Item = usize> {
    let targets = match *exit {
        Exit::Goto(next) => [Some(next), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        Exit::TryIntoText {
            ok_block,
            err_block,
            ..
        }
        | Exit::TryOpenReadonly {
            ok_block,
            err_block,
            ..
        } => [Some(ok_block), Some(err_block)],
        Exit::Return(_) => [None, None],
    };
    targets.into_iter().flatten()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Profile {
    Buffer,
    File,
}

#[cfg(test)]
fn order(f: &BufferFunction) -> Result<Vec<usize>, String> {
    order_profile(f, Profile::Buffer)
}

fn order_profile(f: &BufferFunction, profile: Profile) -> Result<Vec<usize>, String> {
    if !f.params.is_empty()
        || f.blocks.len() > 256
        || f.locals.len() > 256
        || f.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > 4096
    {
        return Err("unsupported closed byte-buffer CFG profile".into());
    }
    // Recheck the exact profile associated with the unforgeable admission
    // token. The ordinary buffer token cannot opt into hosted files.
    match profile {
        Profile::Buffer => byte_buffer::check_multi(f),
        Profile::File => byte_buffer::check_file(f),
    }
    .map_err(|e| format!("invalid byte-buffer CFG: {e:?}"))?;
    let mut incoming = vec![0; f.blocks.len()];
    for block in &f.blocks {
        for to in edges(&block.exit) {
            incoming[to] += 1;
        }
    }
    let mut ready: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, count)| (*count == 0).then_some(id))
        .collect();
    let mut ordered = Vec::new();
    let mut reachable = BTreeSet::from([f.entry]);
    let mut visited = 0;
    while let Some(id) = ready.pop_front() {
        visited += 1;
        let live = reachable.contains(&id);
        if live {
            ordered.push(id);
        }
        for to in edges(&f.blocks[id].exit) {
            if live {
                reachable.insert(to);
            }
            incoming[to] -= 1;
            if incoming[to] == 0 {
                ready.push_back(to);
            }
        }
    }
    if visited != f.blocks.len() {
        return Err("cyclic byte-buffer CFG".into());
    }
    Ok(ordered)
}

const NEW: usize = 0;
const GROW: usize = 1;
const PUSH: usize = 2;
const READ: usize = 3;
const LEN: usize = 5;
const CAP: usize = 6;
const RELEASE: usize = 7;
const READ_STDIN: usize = 8;
const WRITE_STDOUT: usize = 9;
const UTF8: usize = 10;
const APPEND: usize = 11;
const READ_BULK_STDIN: usize = 12;
const FILE_OPEN: usize = 13;
const FILE_READ: usize = 14;
const FILE_CLOSE: usize = 15;
const PATH_VALID: usize = 16;
const FUNCTION_COUNT: usize = 17;

fn runtime_function(id: usize) -> (&'static str, usize) {
    if id < READ_STDIN {
        buffer_link::FUNCTIONS[id]
    } else if id == UTF8 {
        buffer_link::UTF8_FUNCTION
    } else if id == APPEND {
        buffer_link::APPEND_FUNCTION
    } else if (FILE_OPEN..=FILE_CLOSE).contains(&id) {
        buffer_link::FILE_FUNCTIONS[id - FILE_OPEN]
    } else if id == PATH_VALID {
        buffer_link::PATH_VALID_FUNCTION
    } else if id == READ_BULK_STDIN {
        buffer_link::STREAM_READ_FUNCTION
    } else {
        io_link::IO_FUNCTIONS[id - READ_STDIN]
    }
}

fn imports(
    f: &BufferFunction,
    order: &[usize],
    profile: Profile,
) -> Result<BTreeSet<usize>, String> {
    let mut set = BTreeSet::new();
    for &block in order {
        if matches!(f.blocks[block].exit, Exit::TryIntoText { .. }) {
            set.insert(UTF8);
        }
        if matches!(f.blocks[block].exit, Exit::TryOpenReadonly { .. }) {
            if profile != Profile::File {
                return Err("file open outside admitted byte-buffer profile".into());
            }
            set.insert(FILE_OPEN);
        }
        for op in &f.blocks[block].ops {
            set.extend(match op {
                Op::ReserveTo { .. } => &[NEW, GROW, CAP][..],
                Op::Push { .. } => &[PUSH],
                Op::Len { .. } => &[LEN],
                Op::IntoText { .. } | Op::IntoBytes { .. } => &[],
                Op::AppendOwner { .. } => &[NEW, LEN, APPEND],
                Op::Utf8Valid { .. } => &[UTF8],
                Op::At { .. } => &[READ],
                Op::Drop { .. } => &[RELEASE],
                Op::ReadStdinByte { .. } => &[READ_STDIN],
                Op::WriteStdoutByte { .. } => &[WRITE_STDOUT],
                Op::Empty { .. } | Op::Assign { .. } | Op::Eq { .. } => &[],
                Op::PathValid { .. } if profile == Profile::File => &[PATH_VALID],
                Op::FileReadInto { .. } if profile == Profile::File => &[FILE_READ],
                Op::FileClose { .. } if profile == Profile::File => &[FILE_CLOSE],
                Op::PathValid { .. } | Op::FileReadInto { .. } | Op::FileClose { .. } => {
                    return Err("file operation outside admitted byte-buffer profile".into());
                }
            });
        }
    }
    Ok(set)
}

struct Lower<'a, 'b> {
    b: FunctionBuilder<'a>,
    module: &'b mut ObjectModule,
    functions: [Option<cranelift_module::FuncId>; FUNCTION_COUNT],
}

impl Lower<'_, '_> {
    fn value(&mut self, value: Operand) -> Value {
        match value {
            Operand::Local(id) => self.get(id),
            Operand::U8(v) => self.b.ins().iconst(I64, i64::from(v)),
            Operand::U64(v) => self.b.ins().iconst(I64, v as i64),
            Operand::Bool(v) => self.b.ins().iconst(I64, i64::from(v)),
        }
    }

    fn get(&mut self, id: usize) -> Value {
        self.b.use_var(Variable::from_u32(id as u32))
    }

    fn put(&mut self, id: usize, value: Value) {
        self.b.def_var(Variable::from_u32(id as u32), value);
    }

    fn constant(&mut self, id: usize, value: i64) {
        let v = self.b.ins().iconst(I64, value);
        self.put(id, v);
    }

    fn call(&mut self, which: usize, args: &[Value]) -> Value {
        let reference = self.module.declare_func_in_func(
            self.functions[which].expect("fixed operation import declared"),
            self.b.func,
        );
        let inst = self.b.ins().call(reference, args);
        self.b.inst_results(inst)[0]
    }

    fn eq(&mut self, value: Value, immediate: i64) -> Value {
        self.b.ins().icmp_imm(IntCC::Equal, value, immediate)
    }

    fn put_bool(&mut self, dest: usize, value: Value) {
        let word = self.b.ins().uextend(I64, value);
        self.put(dest, word);
    }

    fn require(&mut self, cond: Value) {
        self.b.ins().trapz(cond, TRAP);
    }

    /// Reject unexpected runtime statuses, rather than turning a broken
    /// runtime invariant into a permitted allocation failure.
    fn reserve_result(&mut self, result: Value, success: Value) {
        let limit = self.eq(result, -1);
        let denied = self.eq(result, -7);
        let allowed_failure = self.b.ins().bor(limit, denied);
        let known = self.b.ins().bor(success, allowed_failure);
        self.require(known);
    }

    fn either(
        &mut self,
        condition: Value,
        yes: impl FnOnce(&mut Self),
        no: impl FnOnce(&mut Self),
    ) {
        let yes_block = self.b.create_block();
        let no_block = self.b.create_block();
        let join = self.b.create_block();
        self.b.ins().brif(condition, yes_block, &[], no_block, &[]);
        self.b.switch_to_block(yes_block);
        yes(self);
        self.b.ins().jump(join, &[]);
        self.b.switch_to_block(no_block);
        no(self);
        self.b.ins().jump(join, &[]);
        self.b.switch_to_block(join);
    }

    fn reserve(&mut self, owner: usize, capacity: Value, success: usize) {
        let token = self.get(owner);
        let empty = self.eq(token, 0);
        self.either(
            empty,
            |s| {
                let zero = s.eq(capacity, 0);
                s.either(
                    zero,
                    |s| s.constant(success, 1),
                    |s| {
                        let result = s.call(NEW, &[capacity]);
                        let ok = s.b.ins().icmp_imm(IntCC::SignedGreaterThan, result, 0);
                        s.reserve_result(result, ok);
                        // Failed first allocation leaves the sentinel unchanged.
                        let zero = s.b.ins().iconst(I64, 0);
                        let token = s.b.ins().select(ok, result, zero);
                        s.put(owner, token);
                        s.put_bool(success, ok);
                    },
                );
            },
            |s| {
                let cap = s.call(CAP, &[token]);
                // Positive token means an allocated positive logical capacity.
                let positive = s.b.ins().icmp_imm(IntCC::UnsignedGreaterThan, cap, 0);
                let within =
                    s.b.ins()
                        .icmp_imm(IntCC::UnsignedLessThanOrEqual, cap, 1024 * 1024);
                let valid = s.b.ins().band(positive, within);
                s.require(valid);
                let enough =
                    s.b.ins()
                        .icmp(IntCC::UnsignedLessThanOrEqual, capacity, cap);
                s.either(
                    enough,
                    |s| s.constant(success, 1),
                    |s| {
                        let result = s.call(GROW, &[token, capacity]);
                        let ok = s.eq(result, 0);
                        s.reserve_result(result, ok);
                        s.put_bool(success, ok);
                    },
                );
            },
        );
    }

    fn append(&mut self, dst: usize, src: usize, success: usize) {
        let source = self.get(src);
        let source_sentinel = self.eq(source, 0);
        self.either(
            source_sentinel,
            |s| s.constant(success, 1),
            |s| {
                let count = s.call(LEN, &[source]);
                let valid =
                    s.b.ins()
                        .icmp_imm(IntCC::UnsignedLessThanOrEqual, count, 1024 * 1024);
                s.require(valid);
                let empty = s.eq(count, 0);
                s.either(
                    empty,
                    |s| s.constant(success, 1),
                    |s| {
                        let target = s.get(dst);
                        let target_sentinel = s.eq(target, 0);
                        s.either(
                            target_sentinel,
                            |s| {
                                // A nonempty append into the source-level sentinel
                                // needs one new token of exactly the source length.
                                // Failed allocation leaves the old sentinel untouched.
                                let token = s.call(NEW, &[count]);
                                let ok = s.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
                                s.reserve_result(token, ok);
                                s.either(
                                    ok,
                                    |s| {
                                        let start = s.b.ins().iconst(I64, 0);
                                        let copied = s.call(APPEND, &[token, source, start, count]);
                                        // Fresh distinct target has exact spare capacity and
                                        // cannot need another allocation. Any failure here
                                        // breaks a trusted runtime invariant; trap early.
                                        let known = s.eq(copied, 0);
                                        s.require(known);
                                        s.put(dst, token);
                                        s.constant(success, 1);
                                    },
                                    |s| s.constant(success, 0),
                                );
                            },
                            |s| {
                                let start = s.b.ins().iconst(I64, 0);
                                let copied = s.call(APPEND, &[target, source, start, count]);
                                let ok = s.eq(copied, 0);
                                // Only the two documented resource denials are ordinary
                                // false. Unknown, stale/alias, invalid range, release
                                // errors are not allowed to manufacture a false result.
                                s.reserve_result(copied, ok);
                                s.put_bool(success, ok);
                            },
                        );
                    },
                );
            },
        );
    }
    fn op(&mut self, op: &Op) -> Result<(), String> {
        match *op {
            Op::Assign { dest, value } => {
                let v = self.value(value);
                self.put(dest, v);
            }
            Op::Eq { dest, left, right } => {
                let left = self.value(left);
                let right = self.value(right);
                let equal = self.b.ins().icmp(IntCC::Equal, left, right);
                self.put_bool(dest, equal);
            }
            Op::ReadStdinByte { byte, status } => {
                let value = self.call(READ_STDIN, &[]);
                let valid = self
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedLessThanOrEqual, value, 257);
                self.require(valid);
                let data = self
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedLessThanOrEqual, value, 255);
                let zero = self.b.ins().iconst(I64, 0);
                let initialized_byte = self.b.ins().select(data, value, zero);
                let non_data_status = self.b.ins().iadd_imm(value, -255);
                let status_value = self.b.ins().select(data, zero, non_data_status);
                self.put(byte, initialized_byte);
                self.put(status, status_value);
            }
            Op::WriteStdoutByte { byte, success } => {
                let byte = self.value(byte);
                let result = self.call(WRITE_STDOUT, &[byte]);
                let ok = self.eq(result, 0);
                let error = self.eq(result, -1);
                let known = self.b.ins().bor(ok, error);
                self.require(known);
                self.put_bool(success, ok);
            }
            Op::Empty { owner } => self.constant(owner, 0),
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let capacity = self.value(capacity);
                self.reserve(owner, capacity, success);
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                let token = self.get(owner);
                let value = self.value(byte);
                let empty = self.eq(token, 0);
                self.either(
                    empty,
                    |s| s.constant(success, 0),
                    |s| {
                        let result = s.call(PUSH, &[token, value]);
                        let ok = s.eq(result, 0);
                        let full = s.eq(result, -4);
                        let known = s.b.ins().bor(ok, full);
                        s.require(known);
                        s.put_bool(success, ok);
                    },
                );
            }
            Op::Len { owner, dest } => {
                let token = self.get(owner);
                let empty = self.eq(token, 0);
                self.either(
                    empty,
                    |s| s.constant(dest, 0),
                    |s| {
                        let len = s.call(LEN, &[token]);
                        let within =
                            s.b.ins()
                                .icmp_imm(IntCC::UnsignedLessThanOrEqual, len, 1024 * 1024);
                        s.require(within);
                        s.put(dest, len);
                    },
                );
            }
            // Admission proves the initialized-prefix invariant and exact
            // source owner mode. Each consuming conversion retains the same
            // physical LocalId and opaque native token; no runtime effect.
            Op::IntoText { .. } | Op::IntoBytes { .. } => {}
            Op::AppendOwner { dst, src, success } => self.append(dst, src, success),
            Op::Utf8Valid { owner, dest } => {
                let token = self.get(owner);
                let empty = self.eq(token, 0);
                // The logical source sentinel denotes a live empty owner,
                // but is not a token the native table can resolve.
                self.either(
                    empty,
                    |s| s.constant(dest, 1),
                    |s| {
                        let result = s.call(UTF8, &[token]);
                        // Native validity is canonical 0/1; -1 is an invalid
                        // token and must not become an ordinary false result.
                        let known =
                            s.b.ins()
                                .icmp_imm(IntCC::UnsignedLessThanOrEqual, result, 1);
                        s.require(known);
                        s.put(dest, result);
                    },
                );
            }
            Op::At { owner, index, dest } => {
                let token = self.get(owner);
                let index = self.value(index);
                let result = self.call(READ, &[token, index]);
                let valid = self
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedLessThanOrEqual, result, 255);
                self.require(valid);
                self.put(dest, result);
            }
            Op::PathValid { path, dest } => {
                if self.functions[PATH_VALID].is_none() {
                    return Err("path predicate outside admitted file profile".into());
                }
                let token = self.get(path);
                let empty = self.eq(token, 0);
                self.either(
                    empty,
                    |s| s.constant(dest, 0),
                    |s| {
                        let result = s.call(PATH_VALID, &[token]);
                        let known =
                            s.b.ins()
                                .icmp_imm(IntCC::UnsignedLessThanOrEqual, result, 1);
                        s.require(known);
                        s.put(dest, result);
                    },
                );
            }
            Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            } => {
                if self.functions[FILE_READ].is_none() {
                    return Err("file read outside admitted file profile".into());
                }
                let file = self.get(file);
                let owner = self.get(owner);
                let requested = self.value(requested);
                // The first file proof authorizes exactly a one-byte read.
                let unit_request = self.eq(requested, 1);
                self.require(unit_request);
                let result = self.call(FILE_READ, &[file, owner, requested]);
                let error = self.eq(result, -10);
                let within = self
                    .b
                    .ins()
                    .icmp(IntCC::UnsignedLessThanOrEqual, result, requested);
                let known = self.b.ins().bor(error, within);
                self.require(known);
                let eof = self.eq(result, 0);
                let zero = self.b.ins().iconst(I64, 0);
                let one = self.b.ins().iconst(I64, 1);
                let two = self.b.ins().iconst(I64, 2);
                let actual_count = self.b.ins().select(error, zero, result);
                let not_error_status = self.b.ins().select(eof, one, zero);
                let status_code = self.b.ins().select(error, two, not_error_status);
                self.put(actual, actual_count);
                self.put(status, status_code);
            }
            Op::FileClose { file, success } => {
                if self.functions[FILE_CLOSE].is_none() {
                    return Err("file close outside admitted file profile".into());
                }
                let token = self.get(file);
                let result = self.call(FILE_CLOSE, &[token]);
                let ok = self.eq(result, 0);
                let host_error = self.eq(result, -10);
                let known = self.b.ins().bor(ok, host_error);
                self.require(known);
                // Both ordinary results retire the resource.
                self.constant(file, 0);
                self.put_bool(success, ok);
            }
            Op::Drop { owner } => {
                let token = self.get(owner);
                let empty = self.eq(token, 0);
                self.either(
                    empty,
                    |_| {},
                    |s| {
                        let result = s.call(RELEASE, &[token]);
                        let ok = s.eq(result, 0);
                        s.require(ok);
                    },
                );
                self.constant(owner, 0);
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RuntimeNeeds {
    buffer: bool,
    io: bool,
    utf8: bool,
    bulk: bool,
    file: bool,
    path_valid: bool,
}

fn object(f: &BufferFunction) -> Result<(Vec<u8>, RuntimeNeeds), String> {
    object_profile(f, Profile::Buffer)
}

fn object_profile(f: &BufferFunction, profile: Profile) -> Result<(Vec<u8>, RuntimeNeeds), String> {
    let order = order_profile(f, profile)?;
    let needed = imports(f, &order, profile)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-byte-buffer", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut functions = [None; FUNCTION_COUNT];
    for &i in &needed {
        let (name, nargs) = runtime_function(i);
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(I64); nargs];
        signature.returns.push(ir::AbiParam::new(I64));
        functions[i] = Some(
            module
                .declare_function(name, Linkage::Import, &signature)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut context = module.make_context();
    context.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    context.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &context.func.signature)
        .map_err(|e| e.to_string())?;

    let mut builder_context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut builder_context);
    let blocks: BTreeMap<_, _> = order.iter().map(|&id| (id, b.create_block())).collect();
    for id in 0..f.locals.len() {
        b.declare_var(Variable::from_u32(id as u32), I64);
    }
    let mut lower = Lower {
        b,
        module: &mut module,
        functions,
    };
    for block in order {
        lower.b.switch_to_block(blocks[&block]);
        for op in &f.blocks[block].ops {
            lower.op(op)?;
        }
        match f.blocks[block].exit {
            Exit::Goto(next) => {
                lower.b.ins().jump(blocks[&next], &[]);
            }
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let condition = lower.value(condition);
                lower.b.ins().brif(
                    condition,
                    blocks[&then_block],
                    &[],
                    blocks[&else_block],
                    &[],
                );
            }
            Exit::TryIntoText {
                owner,
                ok_block,
                err_block,
            } => {
                // The proof token checks both typed owner edges. The slot is
                // unchanged: only the current initialized prefix selects its
                // next type. A zero token denotes valid, empty text.
                let token = lower.get(owner);
                let empty = lower.eq(token, 0);
                let query = lower.b.create_block();
                lower
                    .b
                    .ins()
                    .brif(empty, blocks[&ok_block], &[], query, &[]);
                lower.b.switch_to_block(query);
                let result = lower.call(UTF8, &[token]);
                let known = lower
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedLessThanOrEqual, result, 1);
                lower.require(known);
                lower
                    .b
                    .ins()
                    .brif(result, blocks[&ok_block], &[], blocks[&err_block], &[]);
            }
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => {
                if profile != Profile::File {
                    return Err("file open outside admitted byte-buffer profile".into());
                }
                let token = lower.get(path);
                let empty = lower.eq(token, 0);
                let empty_error = lower.b.create_block();
                let open = lower.b.create_block();
                lower.b.ins().brif(empty, empty_error, &[], open, &[]);
                lower.b.switch_to_block(empty_error);
                lower.constant(error, 3);
                lower.b.ins().jump(blocks[&err_block], &[]);
                lower.b.switch_to_block(open);
                let result = lower.call(FILE_OPEN, &[token]);
                // Success belongs to the high-bit domain with nonzero
                // serial. Only host failure (1) and bad pathname (3) are
                // ordinary failures in this fresh one-slot proof profile.
                let tagged = lower.b.ins().icmp_imm(IntCC::SignedLessThan, result, 0);
                let serial_nonzero = lower.b.ins().icmp_imm(IntCC::NotEqual, result, i64::MIN);
                let success = lower.b.ins().band(tagged, serial_nonzero);
                let host = lower.eq(result, 1);
                let bad_path = lower.eq(result, 3);
                let normal_error = lower.b.ins().bor(host, bad_path);
                let known = lower.b.ins().bor(success, normal_error);
                lower.require(known);
                let opened = lower.b.create_block();
                let failed = lower.b.create_block();
                lower.b.ins().brif(success, opened, &[], failed, &[]);
                lower.b.switch_to_block(opened);
                lower.put(file, result);
                lower.b.ins().jump(blocks[&ok_block], &[]);
                lower.b.switch_to_block(failed);
                lower.put(error, result);
                lower.b.ins().jump(blocks[&err_block], &[]);
            }
            Exit::Return(value) => {
                let value = match value {
                    Some(v) => lower.value(v),
                    None => lower.b.ins().iconst(I64, 0),
                };
                lower.b.ins().return_(&[value]);
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    let frame = context
        .compiled_code()
        .ok_or("missing byte-buffer machine code")?
        .frame_size;
    if frame > 256 * 1024 {
        return Err("byte-buffer frame exceeds native budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let utf8 = needed.contains(&UTF8);
    let bulk = needed.contains(&APPEND);
    let file = needed
        .iter()
        .any(|&i| (FILE_OPEN..=FILE_CLOSE).contains(&i));
    let path_valid = needed.contains(&PATH_VALID);
    let needs = RuntimeNeeds {
        buffer: utf8 || bulk || file || path_valid || needed.iter().any(|&i| i < READ_STDIN),
        io: needed
            .iter()
            .any(|&i| (READ_STDIN..=WRITE_STDOUT).contains(&i)),
        utf8,
        bulk,
        file,
        path_valid,
    };
    let names = needed.into_iter().map(|i| runtime_function(i).0).collect();
    buffer_link::validate_object(&bytes, &names, &["rable_main"].into())?;
    Ok((bytes, needs))
}

pub(super) fn emit(
    verified: &rable_logic::VerifiedByteBuffer,
    output: &Path,
) -> Result<(), String> {
    emit_object(object(verified.function())?, output)
}

pub(super) fn emit_file(
    verified: &rable_logic::VerifiedFileBuffer,
    output: &Path,
) -> Result<(), String> {
    emit_object(object_profile(verified.function(), Profile::File)?, output)
}

fn emit_object((caller, needs): (Vec<u8>, RuntimeNeeds), output: &Path) -> Result<(), String> {
    let runtime = needs
        .buffer
        .then(|| {
            buffer_link::compile_buffer_runtime_config(
                needs.utf8,
                needs.bulk,
                needs.file,
                needs.path_valid,
            )
        })
        .transpose()?;
    let io = needs.io.then(io_link::compile_runtime).transpose()?;
    link_parts(&caller, runtime.as_deref(), io.as_deref(), output)
}

pub(super) fn emit_stream(
    verified: &rable_logic::VerifiedStreamLoop,
    output: &Path,
) -> Result<(), String> {
    stream_lower::emit(verified, output)
}
pub(super) fn emit_bulk_stream(
    verified: &rable_logic::VerifiedBulkStreamLoop,
    output: &Path,
) -> Result<(), String> {
    bulk_stream_lower::emit(verified, output)
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::ownership::byte_buffer::{Block, LocalType};

    fn function() -> BufferFunction {
        BufferFunction {
            locals: vec![
                LocalType::Owner,
                LocalType::Bool,
                LocalType::Bool,
                LocalType::U8,
                LocalType::U64,
            ],
            params: vec![],
            return_type: Some(LocalType::U8),
            entry: 0,
            blocks: vec![
                Block {
                    ops: vec![
                        Op::Empty { owner: 0 },
                        Op::ReserveTo {
                            owner: 0,
                            capacity: Operand::U64(1),
                            success: 1,
                        },
                    ],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 1,
                        else_block: 3,
                    },
                },
                Block {
                    ops: vec![
                        Op::Push {
                            owner: 0,
                            byte: Operand::U8(42),
                            success: 2,
                        },
                        Op::ReserveTo {
                            owner: 0,
                            capacity: Operand::U64(1024 * 1024),
                            success: 1,
                        },
                    ],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 2,
                        else_block: 3,
                    },
                },
                Block {
                    ops: vec![
                        Op::ReserveTo {
                            owner: 0,
                            capacity: Operand::U64(0),
                            success: 1,
                        },
                        Op::Len { owner: 0, dest: 4 },
                        Op::At {
                            owner: 0,
                            index: Operand::U64(0),
                            dest: 3,
                        },
                        Op::Drop { owner: 0 },
                    ],
                    exit: Exit::Return(Some(Operand::Local(3))),
                },
                Block {
                    ops: vec![Op::Drop { owner: 0 }],
                    exit: Exit::Return(Some(Operand::U8(0))),
                },
            ],
        }
    }

    #[test]
    fn native_closed_cfg_success_and_denial() {
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("buffer");
        let verified = rable_logic::verify_byte_buffer(
            &function(),
            &[Some(Operand::U8(0)), Some(Operand::U8(42))],
        )
        .unwrap();
        emit_byte_buffer_elf(&verified, &output).unwrap();
        assert_eq!(Command::new(&output).status().unwrap().code(), Some(42));
        let denied = Command::new("prlimit")
            .args(["--as=524288:524288", "--"])
            .arg(&output)
            .status()
            .unwrap();
        assert_eq!(denied.code(), Some(0));
    }

    #[test]
    fn sentinel_and_limit_failure_do_not_create_native_owner() {
        let f = BufferFunction {
            locals: vec![LocalType::Owner, LocalType::Bool, LocalType::U64],
            params: vec![],
            return_type: Some(LocalType::U64),
            entry: 0,
            blocks: vec![
                Block {
                    ops: vec![
                        Op::Empty { owner: 0 },
                        Op::Push {
                            owner: 0,
                            success: 1,
                            byte: Operand::U8(7),
                        },
                    ],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 4,
                        else_block: 1,
                    },
                },
                Block {
                    ops: vec![Op::ReserveTo {
                        owner: 0,
                        capacity: Operand::U64(u64::MAX),
                        success: 1,
                    }],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 4,
                        else_block: 2,
                    },
                },
                Block {
                    ops: vec![Op::ReserveTo {
                        owner: 0,
                        capacity: Operand::U64(0),
                        success: 1,
                    }],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 3,
                        else_block: 4,
                    },
                },
                Block {
                    ops: vec![Op::Len { owner: 0, dest: 2 }, Op::Drop { owner: 0 }],
                    exit: Exit::Return(Some(Operand::Local(2))),
                },
                Block {
                    ops: vec![Op::Drop { owner: 0 }],
                    exit: Exit::Return(Some(Operand::U64(1))),
                },
            ],
        };
        let verified = rable_logic::verify_byte_buffer(&f, &[Some(Operand::U64(0))]).unwrap();
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("sentinel");
        emit_byte_buffer_elf(&verified, &output).unwrap();
        assert_eq!(Command::new(output).status().unwrap().code(), Some(0));
    }

    #[test]
    fn at_of_empty_owner_is_not_admitted_even_if_structural_cfg_passes() {
        let f = BufferFunction {
            locals: vec![LocalType::Owner, LocalType::U8],
            params: vec![],
            return_type: Some(LocalType::U8),
            entry: 0,
            blocks: vec![Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::At {
                        owner: 0,
                        index: Operand::U64(0),
                        dest: 1,
                    },
                    Op::Drop { owner: 0 },
                ],
                exit: Exit::Return(Some(Operand::Local(1))),
            }],
        };
        assert!(byte_buffer::check(&f).is_ok());
        assert!(rable_logic::verify_byte_buffer(&f, &[Some(Operand::U8(0))]).is_err());
    }

    #[test]
    fn admitted_io_cfg_has_exact_bytes_and_normal_error_results() {
        use std::{io::Write, process::Stdio};
        let f = BufferFunction {
            locals: vec![LocalType::U8, LocalType::U8, LocalType::Bool],
            params: vec![],
            return_type: Some(LocalType::U8),
            entry: 0,
            blocks: vec![
                Block {
                    ops: vec![
                        Op::Assign {
                            dest: 0,
                            value: Operand::U8(201),
                        },
                        Op::ReadStdinByte { byte: 0, status: 1 },
                        Op::Eq {
                            dest: 2,
                            left: Operand::Local(1),
                            right: Operand::U8(0),
                        },
                    ],
                    exit: Exit::Branch {
                        condition: Operand::Local(2),
                        then_block: 1,
                        else_block: 2,
                    },
                },
                Block {
                    ops: vec![Op::WriteStdoutByte {
                        byte: Operand::Local(0),
                        success: 2,
                    }],
                    exit: Exit::Branch {
                        condition: Operand::Local(2),
                        then_block: 3,
                        else_block: 4,
                    },
                },
                Block {
                    ops: vec![Op::Eq {
                        dest: 2,
                        left: Operand::Local(0),
                        right: Operand::U8(0),
                    }],
                    exit: Exit::Branch {
                        condition: Operand::Local(2),
                        then_block: 5,
                        else_block: 6,
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::Return(Some(Operand::U8(0))),
                },
                Block {
                    ops: vec![],
                    exit: Exit::Return(Some(Operand::U8(3))),
                },
                Block {
                    ops: vec![],
                    exit: Exit::Return(Some(Operand::Local(1))),
                },
                Block {
                    ops: vec![],
                    exit: Exit::Return(Some(Operand::U8(4))),
                },
            ],
        };
        let allowed = [0, 1, 2, 3].map(|v| Some(Operand::U8(v)));
        let verified = rable_logic::verify_byte_buffer(&f, &allowed).unwrap();
        let (_, needs) = object(&f).unwrap();
        assert!(!needs.utf8 && !needs.bulk);
        assert!(!needs.buffer && needs.io);
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("admitted-io");
        emit_byte_buffer_elf(&verified, &output).unwrap();
        for byte in [0u8, 201, 255] {
            let mut child = Command::new(&output)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(&[byte, 17]).unwrap();
            let result = child.wait_with_output().unwrap();
            assert_eq!(result.status.code(), Some(0));
            assert_eq!(result.stdout, [byte]);
        }
        let eof = Command::new(&output).stdin(Stdio::null()).output().unwrap();
        assert_eq!(eof.status.code(), Some(1));
        assert!(eof.stdout.is_empty());
        let error = Command::new("bash")
            .args(["-c", "exec \"$1\" 0<&-", "rable-io"])
            .arg(&output)
            .output()
            .unwrap();
        assert_eq!(error.status.code(), Some(2));
        assert!(error.stdout.is_empty());
        let denied = Command::new("bash")
            .args(["-c", "printf X | \"$1\" 1>&-", "rable-io"])
            .arg(&output)
            .output()
            .unwrap();
        assert_eq!(denied.status.code(), Some(3));
        assert!(denied.stdout.is_empty());
    }

    #[test]
    fn admitted_mixed_cfg_links_both_runtime_objects() {
        use std::process::Stdio;
        let f = BufferFunction {
            locals: vec![LocalType::Owner, LocalType::Bool, LocalType::U8],
            params: vec![],
            return_type: Some(LocalType::U8),
            entry: 0,
            blocks: vec![
                Block {
                    ops: vec![
                        Op::Empty { owner: 0 },
                        Op::ReserveTo {
                            owner: 0,
                            capacity: Operand::U64(1),
                            success: 1,
                        },
                    ],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 1,
                        else_block: 3,
                    },
                },
                Block {
                    ops: vec![Op::Push {
                        owner: 0,
                        byte: Operand::U8(255),
                        success: 1,
                    }],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 2,
                        else_block: 3,
                    },
                },
                Block {
                    ops: vec![
                        Op::At {
                            owner: 0,
                            index: Operand::U64(0),
                            dest: 2,
                        },
                        Op::WriteStdoutByte {
                            byte: Operand::Local(2),
                            success: 1,
                        },
                        Op::Drop { owner: 0 },
                    ],
                    exit: Exit::Branch {
                        condition: Operand::Local(1),
                        then_block: 4,
                        else_block: 5,
                    },
                },
                Block {
                    ops: vec![Op::Drop { owner: 0 }],
                    exit: Exit::Return(Some(Operand::U8(1))),
                },
                Block {
                    ops: vec![],
                    exit: Exit::Return(Some(Operand::U8(0))),
                },
                Block {
                    ops: vec![],
                    exit: Exit::Return(Some(Operand::U8(2))),
                },
            ],
        };
        let allowed = [0, 1, 2].map(|v| Some(Operand::U8(v)));
        let verified = rable_logic::verify_byte_buffer(&f, &allowed).unwrap();
        let (_, needs) = object(&f).unwrap();
        assert!(!needs.utf8 && !needs.bulk);
        assert!(needs.buffer && needs.io);
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("mixed");
        emit_byte_buffer_elf(&verified, &output).unwrap();
        let result = Command::new(&output)
            .stdout(Stdio::piped())
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(0));
        assert_eq!(result.stdout, [255]);
    }
    // Nonadjacent local IDs exercise independent native SSA owner variables,
    // alongside status and byte/length temporaries modified across branches.
    const OWNERS: [(usize, u8); 4] = [(0, 31), (2, 63), (4, 127), (6, 255)];
    const OK: usize = 1;
    const GROW_OK: usize = 3;
    const BYTE: usize = 5;
    const LEN_WORD: usize = 7;

    fn gate(
        blocks: &mut Vec<Block>,
        ops: Vec<Op>,
        expected: bool,
        next: usize,
        bad: usize,
    ) -> usize {
        let id = blocks.len();
        let (then_block, else_block) = if expected { (next, bad) } else { (bad, next) };
        blocks.push(Block {
            ops,
            exit: Exit::Branch {
                condition: Operand::Local(OK),
                then_block,
                else_block,
            },
        });
        id
    }

    fn finish(blocks: &mut Vec<Block>, owners: &[(usize, u8)], result: u8) -> usize {
        let id = blocks.len();
        blocks.push(Block {
            ops: owners
                .iter()
                .map(|&(owner, _)| Op::Drop { owner })
                .collect(),
            exit: Exit::Return(Some(Operand::U8(result))),
        });
        id
    }

    fn framed_finish(blocks: &mut Vec<Block>, result: u8) -> usize {
        let next = finish(blocks, &OWNERS[1..], result);
        let bad = finish(blocks, &OWNERS[1..], 99);
        gate(
            blocks,
            vec![
                Op::Drop { owner: OWNERS[0].0 },
                Op::At {
                    owner: OWNERS[1].0,
                    index: Operand::U64(0),
                    dest: BYTE,
                },
                Op::Eq {
                    dest: OK,
                    left: Operand::Local(BYTE),
                    right: Operand::U8(OWNERS[1].1),
                },
            ],
            true,
            next,
            bad,
        )
    }

    fn four_owner_fixture() -> BufferFunction {
        let mut blocks = Vec::new();
        // All owners remain logically live even on a failed positive reserve;
        // the first-allocation denial path releases all four, including sentinels.
        let initial_denial = finish(&mut blocks, &OWNERS, 0);
        let broken_frame = finish(&mut blocks, &OWNERS, 99);
        let success_finish = framed_finish(&mut blocks, 42);
        let denied_finish = framed_finish(&mut blocks, 1);
        let success = gate(
            &mut blocks,
            vec![
                Op::At {
                    owner: OWNERS[0].0,
                    index: Operand::U64(1),
                    dest: BYTE,
                },
                Op::Eq {
                    dest: OK,
                    left: Operand::Local(BYTE),
                    right: Operand::U8(88),
                },
            ],
            true,
            success_finish,
            broken_frame,
        );
        let success = gate(
            &mut blocks,
            vec![Op::Push {
                owner: OWNERS[0].0,
                byte: Operand::U8(88),
                success: OK,
            }],
            true,
            success,
            broken_frame,
        );
        let denied = gate(
            &mut blocks,
            vec![Op::Push {
                owner: OWNERS[0].0,
                byte: Operand::U8(88),
                success: OK,
            }],
            false,
            denied_finish,
            broken_frame,
        );
        let branch = blocks.len();
        blocks.push(Block {
            ops: vec![],
            exit: Exit::Branch {
                condition: Operand::Local(GROW_OK),
                then_block: success,
                else_block: denied,
            },
        });

        // Both actual allocation outcomes must preserve all four lengths and
        // initialized values, including the owner on which growth was attempted.
        let mut next = branch;
        for &(owner, value) in OWNERS.iter().rev() {
            next = gate(
                &mut blocks,
                vec![
                    Op::Len {
                        owner,
                        dest: LEN_WORD,
                    },
                    Op::Eq {
                        dest: OK,
                        left: Operand::Local(LEN_WORD),
                        right: Operand::U64(1),
                    },
                ],
                true,
                next,
                broken_frame,
            );
            next = gate(
                &mut blocks,
                vec![
                    Op::At {
                        owner,
                        index: Operand::U64(0),
                        dest: BYTE,
                    },
                    Op::Eq {
                        dest: OK,
                        left: Operand::Local(BYTE),
                        right: Operand::U8(value),
                    },
                ],
                true,
                next,
                broken_frame,
            );
        }
        let grow = blocks.len();
        blocks.push(Block {
            ops: vec![Op::ReserveTo {
                owner: OWNERS[0].0,
                capacity: Operand::U64(1024 * 1024),
                success: GROW_OK,
            }],
            exit: Exit::Goto(next),
        });
        next = grow;
        for &(owner, value) in OWNERS.iter().rev() {
            next = gate(
                &mut blocks,
                vec![Op::Push {
                    owner,
                    byte: Operand::U8(value),
                    success: OK,
                }],
                true,
                next,
                broken_frame,
            );
            next = gate(
                &mut blocks,
                vec![Op::ReserveTo {
                    owner,
                    capacity: Operand::U64(1),
                    success: OK,
                }],
                true,
                next,
                initial_denial,
            );
        }
        let entry = blocks.len();
        blocks.push(Block {
            ops: OWNERS
                .iter()
                .map(|&(owner, _)| Op::Empty { owner })
                .collect(),
            exit: Exit::Goto(next),
        });
        BufferFunction {
            locals: vec![
                LocalType::Owner,
                LocalType::Bool,
                LocalType::Owner,
                LocalType::Bool,
                LocalType::Owner,
                LocalType::U8,
                LocalType::Owner,
                LocalType::U64,
            ],
            params: vec![],
            return_type: Some(LocalType::U8),
            entry,
            blocks,
        }
    }

    #[test]
    fn four_owners_keep_distinct_native_frames_on_growth_and_denial() {
        let f = four_owner_fixture();
        let allowed = [0, 1, 42].map(|v| Some(Operand::U8(v)));
        assert!(rable_logic::verify_byte_buffer(&f, &allowed).is_err());
        let verified = rable_logic::verify_byte_buffer_multi(&f, &allowed).unwrap();
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("four-owners");
        emit_byte_buffer_elf(&verified, &output).unwrap();
        // Four independent mmaps succeed at small size; growth changes only
        // the first token's mapping and the other owners retain their bytes.
        assert_eq!(Command::new(&output).status().unwrap().code(), Some(42));
        // All four page-sized initial allocations still fit; the 1 MiB grow
        // actually fails and all four initialized prefixes remain intact.
        let denied = Command::new("prlimit")
            .args(["--as=524288:524288", "--"])
            .arg(&output)
            .status()
            .unwrap();
        assert_eq!(denied.code(), Some(1));
    }

    #[test]
    fn fifth_declared_owner_never_gets_native_admission() {
        let mut f = four_owner_fixture();
        f.locals.push(LocalType::Owner);
        assert!(order(&f).is_err());
        let allowed = [0, 1, 42].map(|v| Some(Operand::U8(v)));
        assert!(rable_logic::verify_byte_buffer_multi(&f, &allowed).is_err());
    }
    #[test]
    fn verified_string_typestate_erases_to_identical_machine_object() {
        let f = BufferFunction {
            locals: vec![LocalType::Owner, LocalType::Bool, LocalType::U64],
            params: vec![],
            return_type: Some(LocalType::U64),
            entry: 0,
            blocks: vec![Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        capacity: Operand::U64(1),
                        success: 1,
                    },
                    Op::Push {
                        owner: 0,
                        byte: Operand::U8(65),
                        success: 1,
                    },
                    Op::IntoText { owner: 0 },
                    Op::Len { owner: 0, dest: 2 },
                    Op::IntoBytes { owner: 0 },
                    Op::Drop { owner: 0 },
                ],
                exit: Exit::Return(Some(Operand::Local(2))),
            }],
        };
        let allowed = [0, 1].map(|v| Some(Operand::U64(v)));
        let verified = rable_logic::verify_byte_buffer_multi(&f, &allowed).unwrap();
        let actual = object(verified.function()).unwrap();

        // Both admitted CFGs share all local IDs, scalar instructions,
        // initialized bytes and ownership lifetime. Removing only the
        // source-level text markers must yield identical object bytes
        // and runtime configuration.
        let mut erased = f.clone();
        erased.blocks[0]
            .ops
            .retain(|op| !matches!(op, Op::IntoText { .. } | Op::IntoBytes { .. }));
        let verified_erased = rable_logic::verify_byte_buffer_multi(&erased, &allowed).unwrap();
        assert_eq!(actual, object(verified_erased.function()).unwrap());
        assert!(!actual.1.utf8 && !actual.1.bulk); // no native UTF-8 query selected
    }
    #[test]
    fn scalar_closed_cfg_does_not_link_runtime() {
        let f = BufferFunction {
            locals: vec![],
            params: vec![],
            return_type: Some(LocalType::Bool),
            entry: 0,
            blocks: vec![Block {
                ops: vec![],
                exit: Exit::Return(Some(Operand::Bool(true))),
            }],
        };
        let (_, needs) = object(&f).unwrap();
        assert!(!needs.utf8 && !needs.bulk);
        assert!(!needs.buffer && !needs.io);
        let verified = rable_logic::verify_byte_buffer(&f, &[Some(Operand::Bool(true))]).unwrap();
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("scalar");
        emit_byte_buffer_elf(&verified, &output).unwrap();
        assert_eq!(Command::new(output).status().unwrap().code(), Some(1));
    }
    #[test]
    fn invalid_cfg_does_not_replace_artifact() {
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("preserve");
        fs::write(&output, b"old").unwrap();
        let mut f = function();
        f.blocks[2].ops.pop(); // missing owner drop
        assert!(object(&f).is_err());
        assert!(
            rable_logic::verify_byte_buffer(&f, &[Some(Operand::U8(0)), Some(Operand::U8(42))])
                .is_err()
        );
        assert_eq!(fs::read(output).unwrap(), b"old");
        let mut f = function();
        f.blocks[3].exit = Exit::Goto(3);
        assert!(order(&f).is_err());
    }
}

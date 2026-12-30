//! Private exact-source width emission. This consumes a sealed proof and
//! obtains its plan internally; no other caller may supply actions or guard
//! evidence. Returned text is not an admitted executable or public route.

use super::asm::{
    Assembler, Condition, DivisionResult, FrameLayout, IntegerWidth, Label, Register,
    ShiftDirection, Signedness as MachineSign, StackSlot,
};
use super::asm::{FunctionId, RelocatableFunction};
#[cfg(any(test, feature = "own-o0-experimental"))]
use super::copy_abi::CopyFrame;
#[cfg(any(test, feature = "own-o0-experimental"))]
use super::copy_lower::CopyPlan;
use super::loop_flow::plan_loop_width;
use super::width_lower::plan_selected_width;
use super::width_lower::{Action, GuardSite, Step, Tail, WidthPlan, plan_width};
use super::word_width::{MathValue, Signedness, Width, WordKind};
use rable_logic::VerifiedProgram;
use rable_mir::{BinOp, CheckKind};

use Register::{Rax, Rcx};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CheckSite {
    pub(super) site: GuardSite,
    pub(super) offset: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct GuardEmission {
    pub(super) site: GuardSite,
    pub(super) start: usize,
    pub(super) end: usize,
    /// Proof-only checked arithmetic retains the exact original guard but
    /// does not manufacture a runtime-width truncation. Some checked casts
    /// require no machine bounds check when the source range is contained.
    pub(super) machine_guard: bool,
}

#[derive(Debug)]
pub(super) struct WidthEmission {
    pub(super) bytes: Vec<u8>,
    pub(super) frame_bytes: u32,
    pub(super) block_offsets: Vec<usize>,
    pub(super) check_sites: Vec<CheckSite>,
    pub(super) guards: Vec<GuardEmission>,
    pub(super) trap_offset: Option<usize>,
    pub(super) result: WordKind,
}

/// The exact source CFG edge emitted by the shared scalar lowering. A
/// logical natural backedge need not have a negative machine displacement:
/// source dominance, not layout order, determines its ranking cutpoint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LoopEdgeKind {
    Jump,
    BranchTrue,
    BranchFalse,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LoopEdge {
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) offset: usize,
    pub(super) kind: LoopEdgeKind,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct LoopHeader {
    pub(super) block: usize,
    pub(super) dead: bool,
    pub(super) backedges: Vec<usize>,
}

/// Private raw text, not an accepted image. Ranking/invariants remain in
/// the original sealed proof, not a machine trip-count or executable guard.
#[derive(Debug)]
pub(super) struct LoopEmission {
    pub(super) width: WidthEmission,
    pub(super) edges: Vec<LoopEdge>,
    pub(super) headers: Vec<LoopHeader>,
}

fn error(why: &str) -> String {
    format!("private scalar width emission: {why}")
}

fn asm_error(why: super::asm::AsmError) -> String {
    error(&why.to_string())
}

fn machine_integer(kind: WordKind) -> Result<(IntegerWidth, MachineSign), String> {
    let WordKind::Integer { width, sign } = kind else {
        return Err(error("integer machine operation received bool"));
    };
    Ok((
        match width {
            Width::W8 => IntegerWidth::W8,
            Width::W16 => IntegerWidth::W16,
            Width::W32 => IntegerWidth::W32,
            Width::W64 => IntegerWidth::W64,
        },
        match sign {
            Signedness::Signed => MachineSign::Signed,
            Signedness::Unsigned => MachineSign::Unsigned,
        },
    ))
}

fn comparison(op: BinOp, kind: WordKind) -> Result<Condition, String> {
    if op == BinOp::Eq {
        return Ok(Condition::Eq);
    }
    if op == BinOp::Ne {
        return Ok(Condition::Ne);
    }
    let (_, signed) = machine_integer(kind)?;
    Ok(match (op, signed) {
        (BinOp::Lt, MachineSign::Signed) => Condition::Less,
        (BinOp::Le, MachineSign::Signed) => Condition::LessEq,
        (BinOp::Gt, MachineSign::Signed) => Condition::Greater,
        (BinOp::Ge, MachineSign::Signed) => Condition::GreaterEq,
        (BinOp::Lt, MachineSign::Unsigned) => Condition::Below,
        (BinOp::Le, MachineSign::Unsigned) => Condition::BelowEq,
        (BinOp::Gt, MachineSign::Unsigned) => Condition::Above,
        (BinOp::Ge, MachineSign::Unsigned) => Condition::AboveEq,
        _ => return Err(error("unsupported scalar comparison")),
    })
}

fn word_constant(kind: WordKind, n: i128) -> Result<u64, String> {
    kind.encode(MathValue::Integer(n)).map_err(|why| {
        error(&format!(
            "machine guard constant not representable: {why:?}"
        ))
    })
}

// Two independently admitted source plans share exactly one scalar machine
// implementation. A Copy local is mapped through its original nominal
// frame (not treated as an original local index of a flattened word array).
#[derive(Clone, Copy)]
enum ScalarSlots<'a, 'p> {
    Dense {
        locals: &'a [WordKind],
        source: &'p rable_mir::Function,
        scratch_words: usize,
    },
    #[cfg(any(test, feature = "own-o0-experimental"))]
    Copy {
        frame: &'a CopyFrame<'p>,
        stage_words: usize,
        scalar_words: usize,
    },
    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    SelectedCopy {
        frame: &'a super::copy_call_abi::CopyCallFrame<'p>,
        stage_words: usize,
        scalar_words: usize,
    },
}

/// Proof view used only inside the scalar opcode emitter. Prefix conditional
/// evidence never manufactures or exports an ordinary VerifiedProgram.
#[derive(Clone, Copy)]
enum ScalarProof<'p> {
    Ordinary(&'p VerifiedProgram),
    #[cfg(any(test, feature = "own-o0-prefix-model"))]
    Prefix(&'p rable_logic::file_prefix_composite::PrivatePrefixAbi<'p>),
}
impl<'p> ScalarProof<'p> {
    fn program(self) -> &'p rable_mir::Program {
        match self {
            Self::Ordinary(p) => p.program(),
            #[cfg(any(test, feature = "own-o0-prefix-model"))]
            Self::Prefix(p) => p.program(),
        }
    }
    fn check_proved(self, function: &str, id: u32) -> bool {
        match self {
            Self::Ordinary(p) => p.check_proved(function, id),
            #[cfg(any(test, feature = "own-o0-prefix-model"))]
            Self::Prefix(p) => p.check_proved(function, id),
        }
    }
}
/// The ordinary and Prefix source view retains its original program access.
/// Fold conditional contracts are a distinct check-only authority bound to
/// the exact original planned namespace, never an ordinary source proof.
enum CheckAuthority<'a, 'p> {
    #[cfg(any(test, feature = "own-o0-stream-report-model"))]
    Stream {
        plan: &'a super::stream_callback_plan::Plan<'p>,
        identity: super::stream_callback_plan::Identity,
    },
    Source {
        proof: ScalarProof<'p>,
        _scope: std::marker::PhantomData<&'a ()>,
    },
    #[cfg(any(test, feature = "own-o0-file-fold-model"))]
    Fold {
        plan: &'a super::file_fold_callback_plan::Plan<'p>,
        namespace: super::file_fold_callback_plan::Namespace,
    },
}
impl<'a, 'p> CheckAuthority<'a, 'p> {
    fn source(proof: ScalarProof<'p>) -> Self {
        Self::Source {
            proof,
            _scope: std::marker::PhantomData,
        }
    }
    fn check_proved(&self, function: &str, id: u32) -> bool {
        match self {
            Self::Source { proof, .. } => proof.check_proved(function, id),
            #[cfg(any(test, feature = "own-o0-stream-report-model"))]
            Self::Stream { plan, identity } => plan.frames.get(&identity.source).is_some_and(|f| {
                f.identity == *identity
                    && f.source.name == function
                    && plan
                        .caller
                        .abi
                        .program()
                        .functions
                        .get(identity.source)
                        .is_some_and(|src| std::ptr::eq(src, f.source))
                    && plan.caller.abi.check_proved(function, id)
            }),
            #[cfg(any(test, feature = "own-o0-file-fold-model"))]
            Self::Fold {
                plan,
                namespace: super::file_fold_callback_plan::Namespace::Fold,
            } => plan.fold_abi().check_proved(function, id),
            #[cfg(any(test, feature = "own-o0-file-fold-model"))]
            Self::Fold {
                plan,
                namespace: super::file_fold_callback_plan::Namespace::Formatter,
            } => plan
                .report_abi()
                .is_some_and(|p| p.formatter_check_proved(function, id)),
        }
    }
}
pub(super) struct Emitter<'a, 'p> {
    pub(super) a: Assembler,
    frame: FrameLayout,
    proof: CheckAuthority<'a, 'p>,
    function: &'p str,
    slots: ScalarSlots<'a, 'p>,
    pub(super) trap: Option<Label>,
    pub(super) check_sites: Vec<CheckSite>,
    pub(super) guards: Vec<GuardEmission>,
}

impl<'a, 'p> Emitter<'a, 'p> {
    pub(super) fn dense(
        proof: &'p VerifiedProgram,
        function: &str,
        locals: &'a [WordKind],
        scratch_words: usize,
        frame: FrameLayout,
    ) -> Result<Self, String> {
        Self::dense_for_transport(
            proof,
            function,
            locals,
            scratch_words,
            frame,
            super::width_abi::ScalarTransport::Register6,
        )
    }
    pub(super) fn dense_for_transport(
        proof: &'p VerifiedProgram,
        function: &str,
        locals: &'a [WordKind],
        scratch_words: usize,
        frame: FrameLayout,
        transport: super::width_abi::ScalarTransport,
    ) -> Result<Self, String> {
        Self::dense_scoped(
            ScalarProof::Ordinary(proof),
            function,
            locals,
            scratch_words,
            frame,
            transport,
        )
    }
    #[cfg(any(test, feature = "own-o0-prefix-model"))]
    pub(super) fn dense_prefix(
        abi: &'p rable_logic::file_prefix_composite::PrivatePrefixAbi<'p>,
        function: &str,
        locals: &'a [WordKind],
        scratch_words: usize,
        frame: FrameLayout,
    ) -> Result<Self, String> {
        if abi.entries().helper.name != function {
            return Err(error(
                "conditional prefix emitter is only the exact original helper",
            ));
        }
        Self::dense_scoped(
            ScalarProof::Prefix(abi),
            function,
            locals,
            scratch_words,
            frame,
            super::width_abi::ScalarTransport::Register6,
        )
    }
    fn dense_scoped(
        proof: ScalarProof<'p>,
        function: &str,
        locals: &'a [WordKind],
        scratch_words: usize,
        frame: FrameLayout,
        transport: super::width_abi::ScalarTransport,
    ) -> Result<Self, String> {
        let mut names = proof
            .program()
            .functions
            .iter()
            .filter(|f| f.name == function);
        let source = names
            .next()
            .ok_or_else(|| error("dense emitter source function absent"))?;
        if names.next().is_some()
            || !source.verified
            || !source.total
            || source.locals.len() != locals.len()
            || source
                .locals
                .iter()
                .zip(locals)
                .any(|(local, kind)| WordKind::from_ty(&local.ty).ok() != Some(*kind))
        {
            return Err(error("dense scalar frame differs from original proof"));
        }
        let needed = locals
            .len()
            .checked_add(scratch_words)
            .ok_or_else(|| error("dense scalar frame extent overflow"))?;
        let limit = transport.limit();
        let data_bank_limit = if limit > 6 {
            limit + (limit - 6) + 1
        } else {
            6
        };
        if needed > frame.slot_count() || frame.slot_count() - needed > data_bank_limit {
            return Err(error("dense scalar frame role extent differs"));
        }
        Ok(Self {
            a: Assembler::new(),
            frame,
            proof: CheckAuthority::source(proof),
            function: &source.name,
            slots: ScalarSlots::Dense {
                locals,
                source,
                scratch_words,
            },
            trap: None,
            check_sites: Vec::new(),
            guards: Vec::new(),
        })
    }

    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn for_copy(plan: &'a CopyPlan<'p>) -> Result<Self, String> {
        Self::for_copy_frame(plan.proof, &plan.frame, plan.stage_words, plan.scalar_words)
    }

    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn for_copy_frame(
        proof: &'p VerifiedProgram,
        frame: &'a CopyFrame<'p>,
        stage_words: usize,
        scalar_words: usize,
    ) -> Result<Self, String> {
        let [source] = proof.program().functions.as_slice() else {
            return Err(error("Copy frame requires one source function"));
        };
        if !std::ptr::eq(frame.source(), source)
            || stage_words.checked_add(scalar_words) != Some(frame.scratch_words())
        {
            return Err(error(
                "Copy frame no longer matches exact scalar source plan",
            ));
        }
        Ok(Self {
            a: Assembler::new(),
            frame: frame.layout(),
            proof: CheckAuthority::source(ScalarProof::Ordinary(proof)),
            function: &source.name,
            slots: ScalarSlots::Copy {
                frame,
                stage_words,
                scalar_words,
            },
            trap: None,
            check_sites: Vec::new(),
            guards: Vec::new(),
        })
    }

    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    pub(super) fn for_selected_copy(
        proof: &'p VerifiedProgram,
        frame: &'a super::copy_call_abi::CopyCallFrame<'p>,
        stage_words: usize,
        scalar_words: usize,
    ) -> Result<Self, String> {
        let source = frame.source();
        if !proof
            .program()
            .functions
            .iter()
            .any(|f| std::ptr::eq(f, source))
            || !source.verified
            || !source.total
        {
            return Err(error("selected Copy scalar source differs"));
        }
        let total = stage_words
            .checked_add(scalar_words)
            .ok_or_else(|| error("selected Copy scalar bank overflow"))?;
        if (total > 0 && frame.scratch(total - 1).is_err()) || frame.scratch(total).is_ok() {
            return Err(error("selected Copy scalar bank extent differs"));
        }
        Ok(Self {
            a: Assembler::new(),
            frame: frame.layout(),
            proof: CheckAuthority::source(ScalarProof::Ordinary(proof)),
            function: &source.name,
            slots: ScalarSlots::SelectedCopy {
                frame,
                stage_words,
                scalar_words,
            },
            trap: None,
            check_sites: vec![],
            guards: vec![],
        })
    }

    /// Scoped conditional authority is retained by reference, not converted
    /// into a general ordinary VerifiedProgram. Exact original function and
    /// frame are obtained from the independently planned FileFold body.
    #[cfg(any(test, feature = "own-o0-file-fold-model"))]
    pub(super) fn for_scoped_fold(
        plan: &'a super::copy_lower::selected::fold::Plan<'p>,
        identity: super::file_fold_callback_plan::Identity,
    ) -> Result<Self, String> {
        use super::file_fold_callback_plan::Namespace;
        let (source_graph, graph) = match identity.namespace {
            Namespace::Fold => (&plan.original.fold, &plan.fold),
            Namespace::Formatter => (
                plan.original
                    .formatter
                    .as_ref()
                    .ok_or_else(|| error("scoped formatter source absent"))?,
                plan.formatter
                    .as_ref()
                    .ok_or_else(|| error("scoped formatter frame absent"))?,
            ),
        };
        let original = source_graph
            .frames
            .get(&identity.source)
            .ok_or_else(|| error("scoped exact source absent"))?;
        let body = graph
            .bodies
            .get(&identity.source)
            .ok_or_else(|| error("scoped body absent"))?;
        let frame = graph
            .abi
            .frames
            .get(&identity.source)
            .ok_or_else(|| error("scoped ABI frame absent"))?;
        if original.identity != identity
            || body.identity != identity
            || !std::ptr::eq(original.source, frame.source())
            || !std::ptr::eq(body.source, frame.source())
            || !std::ptr::eq(
                original.source,
                &source_graph.program.functions[identity.source],
            )
            || !original.source.verified
            || !original.source.total
        {
            return Err(error("scoped original body/frame authority differs"));
        }
        let total = body
            .stage_words
            .checked_add(body.scalar_words)
            .ok_or_else(|| error("scoped stage bank overflow"))?;
        if total > 0 && frame.scratch(total - 1).is_err() || frame.scratch(total).is_ok() {
            return Err(error("scoped exact scratch extent differs"));
        }
        Ok(Self {
            a: Assembler::new(),
            frame: frame.layout(),
            proof: CheckAuthority::Fold {
                plan: &plan.original,
                namespace: identity.namespace,
            },
            function: &original.source.name,
            slots: ScalarSlots::SelectedCopy {
                frame,
                stage_words: body.stage_words,
                scalar_words: body.scalar_words,
            },
            trap: None,
            check_sites: vec![],
            guards: vec![],
        })
    }
    /// Construct scalar actions only from the exact selected repeated stream
    /// proof/body/frame. No generic ordinary proof or Fold surrogate.
    #[cfg(any(test, feature = "own-o0-stream-report-model"))]
    pub(super) fn for_scoped_stream(
        plan: &'a super::copy_lower::selected::stream::Plan<'p>,
        identity: super::stream_callback_plan::Identity,
    ) -> Result<Self, String> {
        let original = plan
            .original
            .frames
            .get(&identity.source)
            .ok_or_else(|| error("stream scoped exact source absent"))?;
        let body = plan
            .bodies
            .get(&identity.source)
            .ok_or_else(|| error("stream scoped body absent"))?;
        let frame = plan
            .abi
            .frames
            .get(&identity.source)
            .ok_or_else(|| error("stream scoped ABI frame absent"))?;
        if original.identity != identity
            || body.identity != identity
            || !std::ptr::eq(original.source, frame.source())
            || !std::ptr::eq(body.source, frame.source())
            || plan
                .original
                .caller
                .abi
                .program()
                .functions
                .get(identity.source)
                .is_none_or(|src| !std::ptr::eq(original.source, src))
            || !original.source.verified
            || !original.source.total
            || original.guards.len() != original.source.requires.len()
            || original
                .guards
                .iter()
                .zip(&original.source.requires)
                .any(|(g, e)| !std::ptr::eq(g.source, e) || g.predicate.is_none())
        {
            return Err(error("stream scoped original body/frame authority differs"));
        }
        let total = body
            .stage_words
            .checked_add(body.scalar_words)
            .ok_or_else(|| error("stream scoped stage bank overflow"))?;
        if total > 0 && frame.scratch(total - 1).is_err() || frame.scratch(total).is_ok() {
            return Err(error("stream scoped exact scratch extent differs"));
        }
        Ok(Self {
            a: Assembler::new(),
            frame: frame.layout(),
            proof: CheckAuthority::Stream {
                plan: &plan.original,
                identity,
            },
            function: &original.source.name,
            slots: ScalarSlots::SelectedCopy {
                frame,
                stage_words: body.stage_words,
                scalar_words: body.scalar_words,
            },
            trap: None,
            check_sites: vec![],
            guards: vec![],
        })
    }

    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn assembler(&mut self) -> &mut Assembler {
        &mut self.a
    }

    pub(super) fn position(&self) -> usize {
        self.a.position()
    }

    fn local(&self, i: usize, kind: WordKind) -> Result<StackSlot, String> {
        match self.slots {
            ScalarSlots::Dense { locals, source, .. } => {
                if locals.get(i) != Some(&kind)
                    || source
                        .locals
                        .get(i)
                        .and_then(|local| WordKind::from_ty(&local.ty).ok())
                        != Some(kind)
                {
                    return Err(error("local slot identity/type differs"));
                }
                self.frame.slot(i).map_err(asm_error)
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            ScalarSlots::Copy { frame, .. } => {
                let local = frame.local(i)?;
                if local.shape().lanes() != [kind].as_slice()
                    || WordKind::from_ty(local.shape().ty()).ok() != Some(kind)
                {
                    return Err(error("Copy scalar action not an exact scalar source local"));
                }
                local.word(0)
            }
            #[cfg(any(test, feature = "own-o0-line-report-model"))]
            ScalarSlots::SelectedCopy { frame, .. } => {
                let shape = frame.local_shape(i)?;
                if shape.lanes() != [kind] || WordKind::from_ty(shape.ty()).ok() != Some(kind) {
                    return Err(error("selected Copy scalar local not exact scalar type"));
                }
                frame.local_word(i, 0)
            }
        }
    }

    fn scratch(&self, i: usize) -> Result<StackSlot, String> {
        match self.slots {
            ScalarSlots::Dense {
                locals,
                scratch_words,
                ..
            } => {
                if i >= scratch_words {
                    return Err(error("scratch slot outside retained plan"));
                }
                let offset = locals
                    .len()
                    .checked_add(i)
                    .ok_or_else(|| error("scratch slot index overflow"))?;
                self.frame.slot(offset).map_err(asm_error)
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            ScalarSlots::Copy {
                frame,
                stage_words,
                scalar_words,
            } => {
                if i >= scalar_words {
                    return Err(error("scalar scratch outside separate Copy bank"));
                }
                let offset = stage_words
                    .checked_add(i)
                    .ok_or_else(|| error("Copy scalar scratch index overflow"))?;
                frame.scratch(offset)
            }
            #[cfg(any(test, feature = "own-o0-line-report-model"))]
            ScalarSlots::SelectedCopy {
                frame,
                stage_words,
                scalar_words,
            } => {
                if i >= scalar_words {
                    return Err(error("selected scalar scratch outside exact bank"));
                }
                frame.scratch(
                    stage_words
                        .checked_add(i)
                        .ok_or_else(|| error("selected scratch overflow"))?,
                )
            }
        }
    }

    pub(super) fn check_site(&mut self, site: GuardSite) -> Result<(), String> {
        if !self.proof.check_proved(self.function, site.id) {
            return Err(error("source check is not proved in retained plan"));
        }
        self.check_sites.push(CheckSite {
            site,
            offset: self.position(),
        });
        Ok(())
    }

    fn prepare_pair(&mut self, lhs: usize) -> Result<(), String> {
        let slot = self.scratch(lhs)?;
        self.a.mov_reg(Rcx, Rax).map_err(asm_error)?;
        self.a.load(Rax, slot).map_err(asm_error)
    }

    pub(super) fn guard_trap_label(&mut self) -> Result<Label, String> {
        if let Some(label) = self.trap {
            Ok(label)
        } else {
            let label = self.a.new_label().map_err(asm_error)?;
            self.trap = Some(label);
            Ok(label)
        }
    }

    fn trap_if(&mut self, cc: Condition) -> Result<(), String> {
        let label = self.guard_trap_label()?;
        self.a.jcc(cc, label).map_err(asm_error)
    }

    pub(super) fn guard(
        &self,
        site: GuardSite,
        expected: CheckKind,
        adjacent: &mut Option<GuardSite>,
    ) -> Result<usize, String> {
        if adjacent.take() != Some(site)
            || site.kind != expected
            || !self.proof.check_proved(self.function, site.id)
        {
            return Err(error("guarded opcode lost original adjacent proof binding"));
        }
        Ok(self.a.position())
    }

    pub(super) fn record_guard(&mut self, site: GuardSite, start: usize, machine_guard: bool) {
        self.guards.push(GuardEmission {
            site,
            start,
            end: self.a.position(),
            machine_guard,
        });
    }

    fn divide(&mut self, op: BinOp, kind: WordKind, lhs: usize) -> Result<(), String> {
        let (_, sign) = machine_integer(kind)?;
        let slot = self.scratch(lhs)?;
        let result = match op {
            BinOp::Div => DivisionResult::Quotient,
            BinOp::Rem => DivisionResult::Remainder,
            _ => return Err(error("not division or remainder")),
        };
        // Full-word divisor check, before hardware DIV/IDIV.
        self.a.mov_reg(Rcx, Rax).map_err(asm_error)?;
        self.a.mov_imm(Rax, 0).map_err(asm_error)?;
        self.a.cmp(Rcx, Rax).map_err(asm_error)?;
        self.trap_if(Condition::Eq)?;
        if sign == MachineSign::Signed {
            // Reject declared-width MIN/-1, including narrow integer
            // widths for which hardware IDIV r64 would otherwise succeed.
            let minimum = kind
                .bounds()
                .map_err(|_| error("signed divisor bounds absent"))?
                .0;
            let safe = self.a.new_label().map_err(asm_error)?;
            self.a.mov_imm(Rax, u64::MAX).map_err(asm_error)?;
            self.a.cmp(Rcx, Rax).map_err(asm_error)?;
            self.a.jcc(Condition::Ne, safe).map_err(asm_error)?;
            self.a.load(Rax, slot).map_err(asm_error)?;
            self.a
                .mov_imm(Rcx, word_constant(kind, minimum)?)
                .map_err(asm_error)?;
            self.a.cmp(Rax, Rcx).map_err(asm_error)?;
            self.trap_if(Condition::Eq)?;
            // This branch established that the original divisor is -1.
            self.a.mov_imm(Rcx, u64::MAX).map_err(asm_error)?;
            self.a.bind(safe).map_err(asm_error)?;
        }
        self.a.load(Rax, slot).map_err(asm_error)?;
        self.a.divide_rax(sign, result).map_err(asm_error)
    }

    fn checked_neg(&mut self, kind: WordKind) -> Result<(), String> {
        let (_, sign) = machine_integer(kind)?;
        if sign != MachineSign::Signed {
            return Err(error("unsigned checked negation"));
        }
        let min = kind
            .bounds()
            .map_err(|_| error("negation bounds absent"))?
            .0;
        self.a
            .mov_imm(Rcx, word_constant(kind, min)?)
            .map_err(asm_error)?;
        self.a.cmp(Rax, Rcx).map_err(asm_error)?;
        self.trap_if(Condition::Eq)?;
        self.a.mov_reg(Rcx, Rax).map_err(asm_error)?;
        self.a.mov_imm(Rax, 0).map_err(asm_error)?;
        self.a.sub(Rax, Rcx).map_err(asm_error)
    }

    /// The successful mathematical cast preserves the canonical transport
    /// word. Check only tighter bounds in the *source* ordering, leaving
    /// RAX unchanged. In particular no truncation repairs a failed cast.
    fn checked_cast(&mut self, from: WordKind, to: WordKind) -> Result<bool, String> {
        machine_integer(from)?;
        machine_integer(to)?;
        let (source_min, source_max) = from.bounds().map_err(|_| error("cast source bounds"))?;
        let (target_min, target_max) = to.bounds().map_err(|_| error("cast target bounds"))?;
        let mut guarded = false;
        if target_min > source_min {
            self.a
                .mov_imm(Rcx, word_constant(from, target_min)?)
                .map_err(asm_error)?;
            self.a.cmp(Rax, Rcx).map_err(asm_error)?;
            self.trap_if(comparison(BinOp::Lt, from)?)?;
            guarded = true;
        }
        if target_max < source_max {
            self.a
                .mov_imm(Rcx, word_constant(from, target_max)?)
                .map_err(asm_error)?;
            self.a.cmp(Rax, Rcx).map_err(asm_error)?;
            self.trap_if(comparison(BinOp::Gt, from)?)?;
            guarded = true;
        }
        Ok(guarded)
    }

    fn shift(&mut self, op: BinOp, kind: WordKind, lhs: usize) -> Result<(), String> {
        let (width, sign) = machine_integer(kind)?;
        let WordKind::Integer {
            width: source_width,
            ..
        } = kind
        else {
            return Err(error("missing original shift width"));
        };
        let direction = match op {
            BinOp::Shl => ShiftDirection::Left,
            BinOp::Shr => ShiftDirection::Right,
            _ => return Err(error("not a shift")),
        };
        let slot = self.scratch(lhs)?;
        // Compare the entire original u64 count, never just CL. The bound
        // is the declared source integer width, not x86's count mask.
        self.a.mov_reg(Rcx, Rax).map_err(asm_error)?;
        self.a
            .mov_imm(Rax, u64::from(source_width.bits()))
            .map_err(asm_error)?;
        self.a.cmp(Rcx, Rax).map_err(asm_error)?;
        self.trap_if(Condition::AboveEq)?;
        self.a.load(Rax, slot).map_err(asm_error)?;
        self.a.shift_rax(width, sign, direction).map_err(asm_error)
    }

    fn finite(&mut self, op: BinOp, kind: WordKind, lhs: usize) -> Result<(), String> {
        let (width, sign) = machine_integer(kind)?;
        self.prepare_pair(lhs)?;
        match op {
            BinOp::BitAnd => self.a.and(Rax, Rcx),
            BinOp::BitOr => self.a.or(Rax, Rcx),
            BinOp::BitXor => self.a.xor(Rax, Rcx),
            _ => return Err(error("unsupported finite bitwise opcode")),
        }
        .map_err(asm_error)?;
        self.a.normalize_rax(width, sign).map_err(asm_error)
    }

    pub(super) fn actions(
        &mut self,
        ops: &[Action],
        mut adjacent: Option<GuardSite>,
    ) -> Result<(), String> {
        for &op in ops {
            match op {
                Action::Immediate { kind, bits } => {
                    if !kind.canonical(bits) {
                        return Err(error("noncanonical immediate word"));
                    }
                    self.a.mov_imm(Rax, bits).map_err(asm_error)?;
                }
                Action::Local { local, kind } => {
                    let slot = self.local(local, kind)?;
                    self.a.load(Rax, slot).map_err(asm_error)?;
                }
                Action::Spill { scratch, .. } => {
                    let slot = self.scratch(scratch)?;
                    self.a.store(slot, Rax).map_err(asm_error)?;
                }
                Action::Store { local, kind } => {
                    let slot = self.local(local, kind)?;
                    self.a.store(slot, Rax).map_err(asm_error)?;
                }
                Action::Arithmetic {
                    op,
                    kind,
                    lhs,
                    guard,
                } => {
                    machine_integer(kind)?;
                    let (expected, machine) = match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul => (CheckKind::Overflow, false),
                        BinOp::Div | BinOp::Rem => (CheckKind::Division, true),
                        _ => return Err(error("invalid checked arithmetic opcode")),
                    };
                    let start = self.guard(guard, expected, &mut adjacent)?;
                    if machine {
                        self.divide(op, kind, lhs)?;
                    } else {
                        // These arithmetic instructions operate on the full
                        // canonical words. The exact proved original
                        // representability check authorizes the operation.
                        // There is deliberately no post-result truncation.
                        self.prepare_pair(lhs)?;
                        match op {
                            BinOp::Add => self.a.add(Rax, Rcx),
                            BinOp::Sub => self.a.sub(Rax, Rcx),
                            BinOp::Mul => self.a.imul(Rax, Rcx),
                            _ => return Err(error("invalid full-word arithmetic opcode")),
                        }
                        .map_err(asm_error)?;
                    }
                    self.record_guard(guard, start, machine);
                }
                Action::CheckedNeg { kind, guard } => {
                    let start = self.guard(guard, CheckKind::Overflow, &mut adjacent)?;
                    self.checked_neg(kind)?;
                    self.record_guard(guard, start, true);
                }
                Action::CheckedCast { from, to, guard } => {
                    let start = self.guard(guard, CheckKind::Overflow, &mut adjacent)?;
                    let machine = self.checked_cast(from, to)?;
                    self.record_guard(guard, start, machine);
                }
                Action::Finite {
                    op,
                    kind,
                    lhs,
                    shift_guard,
                } => match (op, shift_guard) {
                    (BinOp::Shl | BinOp::Shr, Some(guard)) => {
                        let start = self.guard(guard, CheckKind::Shift, &mut adjacent)?;
                        self.shift(op, kind, lhs)?;
                        self.record_guard(guard, start, true);
                    }
                    (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor, None) => {
                        self.finite(op, kind, lhs)?;
                    }
                    _ => return Err(error("finite opcode lost exact guard classification")),
                },
                Action::FiniteNot { kind } => {
                    let (width, sign) = machine_integer(kind)?;
                    self.a.mov_imm(Rcx, u64::MAX).map_err(asm_error)?;
                    self.a.xor(Rax, Rcx).map_err(asm_error)?;
                    self.a.normalize_rax(width, sign).map_err(asm_error)?;
                }
                Action::Compare { op, kind, lhs } => {
                    let cc = comparison(op, kind)?;
                    self.prepare_pair(lhs)?;
                    self.a.cmp(Rax, Rcx).map_err(asm_error)?;
                    self.a.setcc(Rax, cc).map_err(asm_error)?;
                }
                Action::BoolNot => {
                    self.a.mov_imm(Rcx, 1).map_err(asm_error)?;
                    self.a.xor(Rax, Rcx).map_err(asm_error)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn finish(
        self,
        block_offsets: Vec<usize>,
        result: WordKind,
    ) -> Result<WidthEmission, String> {
        let (emission, ()) = self.finish_with(block_offsets, result, |assembler| {
            Ok((assembler.finish().map_err(asm_error)?, ()))
        })?;
        Ok(emission)
    }

    fn finish_selected(
        self,
        block_offsets: Vec<usize>,
        result: WordKind,
        selected: FunctionId,
    ) -> Result<(WidthEmission, RelocatableFunction), String> {
        self.finish_with(block_offsets, result, |assembler| {
            let body = assembler.finish_relocatable(selected).map_err(asm_error)?;
            Ok((body.raw_text().to_vec(), body))
        })
    }

    // One shared machine-text finalization and metadata path. Only the
    // explicitly selected object route can install a relocation finalizer.
    fn finish_with<T>(
        mut self,
        block_offsets: Vec<usize>,
        result: WordKind,
        finalize: impl FnOnce(Assembler) -> Result<(Vec<u8>, T), String>,
    ) -> Result<(WidthEmission, T), String> {
        let trap_offset = if let Some(trap) = self.trap {
            let offset = self.a.position();
            self.a.bind(trap).map_err(asm_error)?;
            self.a.trap().map_err(asm_error)?;
            Some(offset)
        } else {
            None
        };
        let (bytes, body) = finalize(self.a)?;
        Ok((
            WidthEmission {
                bytes,
                frame_bytes: self.frame.frame_bytes(),
                block_offsets,
                check_sites: self.check_sites,
                guards: self.guards,
                trap_offset,
                result,
            },
            body,
        ))
    }
}

/// Obtain the exact plan for this proof, emit raw closed-function text and
/// retain source/check offsets for an independent machine observer. No
/// execution, ELF packaging, public admission or fallback is done here.
pub(super) fn emit_width(proof: &VerifiedProgram) -> Result<WidthEmission, String> {
    let plan = plan_width(proof)?;
    // Existing route still obtains only the same acyclic WidthPlan.
    let (width, _, body) = emit_plan(proof, &plan, false)?;
    if body.is_some() {
        return Err(error("ordinary width unexpectedly relocatable"));
    }
    Ok(width)
}

/// Obtain the exact original ranked natural-loop and fixed-point plan.
/// No caller can furnish a detached plan, altered actions or backedge list.
/// This separate entry intentionally does not alter width/public admission.
pub(super) fn emit_loop_width(proof: &VerifiedProgram) -> Result<LoopEmission, String> {
    let loop_plan = plan_loop_width(proof)?;
    let (width, edges, body) = emit_plan(proof, loop_plan.width(), false)?;
    if body.is_some() {
        return Err(error("loop width unexpectedly relocatable"));
    }
    if loop_plan.initialized_on_entry.len() != width.block_offsets.len() {
        return Err(error(
            "loop dataflow extent differs from emitted source labels",
        ));
    }
    let mut headers = Vec::new();
    for header in loop_plan.headers {
        let source = &proof.program().functions[0].blocks[header.block];
        if !std::ptr::eq(header.invariants, source.invariants.as_slice())
            || !source
                .decreases
                .as_ref()
                .is_some_and(|rank| std::ptr::eq(rank, header.measure))
            || header.dead != proof.block_unreachable("main", header.block)
            || header.dead != loop_plan.initialized_on_entry[header.block].is_none()
            || header.backedges.iter().any(|from| {
                !edges
                    .iter()
                    .any(|edge| edge.from == *from && edge.to == header.block)
            })
        {
            return Err(error(
                "emitted loop ranking identity differs from exact source",
            ));
        }
        headers.push(LoopHeader {
            block: header.block,
            dead: header.dead,
            backedges: header.backedges,
        });
    }
    Ok(LoopEmission {
        width,
        edges,
        headers,
    })
}

pub(super) fn emit_selected_width(
    proof: &VerifiedProgram,
    entry: &str,
) -> Result<(WidthEmission, RelocatableFunction), String> {
    let plan = plan_selected_width(proof, entry)?;
    let (emission, _, body) = emit_plan(proof, &plan, true)?;
    Ok((
        emission,
        body.ok_or_else(|| error("selected width body absent"))?,
    ))
}

// Internal implementation only. The sealed-proof entry points above
// obtain their own fully validated plans; no arbitrary action list can be
// supplied by another module.
type SelectedBody = Option<RelocatableFunction>;

fn emit_plan(
    proof: &VerifiedProgram,
    plan: &WidthPlan<'_>,
    selected: bool,
) -> Result<(WidthEmission, Vec<LoopEdge>, SelectedBody), String> {
    if !std::ptr::eq(proof, plan.proof) {
        return Err(error("plan no longer retains exact verification token"));
    }
    let source = proof
        .program()
        .functions
        .get(plan.function)
        .ok_or_else(|| error("width retained source absent"))?;

    if !selected && !source.params.is_empty() {
        return Err(error("closed ordinary width route requires no parameters"));
    }
    if source.params != plan.parameters {
        return Err(error("width retained formals differ"));
    }
    let slots = plan
        .locals
        .len()
        .checked_add(plan.scratch_words)
        .ok_or_else(|| error("frame slot count overflow"))?;
    let frame = FrameLayout::new(slots).map_err(asm_error)?;
    let mut emitter = Emitter::dense(proof, &source.name, &plan.locals, plan.scratch_words, frame)?;
    let mut labels = Vec::new();
    for _ in &plan.blocks {
        labels.push(emitter.a.new_label().map_err(asm_error)?);
    }
    let label = |index: usize| {
        labels
            .get(index)
            .copied()
            .ok_or_else(|| error("source block target outside retained plan"))
    };
    emitter.a.prologue(frame).map_err(asm_error)?;
    for (position, &local) in plan.parameters.iter().enumerate() {
        let slot = frame.slot(local).map_err(asm_error)?;
        if position < 6 {
            emitter
                .a
                .store(slot, Register::sysv_argument(position).map_err(asm_error)?)
                .map_err(asm_error)?;
        } else {
            emitter
                .a
                .load_external_stack_word(position)
                .map_err(asm_error)?;
            emitter.a.store(slot, Rax).map_err(asm_error)?;
        }
    }
    emitter.a.jmp(label(plan.entry)?).map_err(asm_error)?;
    let mut block_offsets = Vec::new();
    let mut edges = Vec::new();
    for (block_id, block) in plan.blocks.iter().enumerate() {
        emitter.a.bind(label(block_id)?).map_err(asm_error)?;
        block_offsets.push(emitter.a.position());
        let mut adjacent = None;
        for (index, step) in block.steps.iter().enumerate() {
            match step {
                Step::Checked(site) => {
                    if site.block != block_id
                        || site.statement != index
                        || !proof.check_proved(&source.name, site.id)
                    {
                        return Err(error(
                            "proved source statement no longer matches width check",
                        ));
                    }
                    adjacent = Some(*site);
                    emitter.check_site(*site)?;
                }
                Step::Assign(ops) => emitter.actions(ops, adjacent.take())?,
            }
        }
        match &block.tail {
            Tail::Return(ops) => {
                emitter.actions(ops, adjacent.take())?;
                emitter.a.epilogue().map_err(asm_error)?;
            }
            Tail::Jump(to) => {
                edges.push(LoopEdge {
                    from: block_id,
                    to: *to,
                    offset: emitter.a.position(),
                    kind: LoopEdgeKind::Jump,
                });
                emitter.a.jmp(label(*to)?).map_err(asm_error)?;
            }
            Tail::Branch { condition, yes, no } => {
                emitter.actions(condition, adjacent.take())?;
                emitter.a.test(Rax, Rax).map_err(asm_error)?;
                edges.push(LoopEdge {
                    from: block_id,
                    to: *yes,
                    offset: emitter.a.position(),
                    kind: LoopEdgeKind::BranchTrue,
                });
                emitter
                    .a
                    .jcc(Condition::Ne, label(*yes)?)
                    .map_err(asm_error)?;
                edges.push(LoopEdge {
                    from: block_id,
                    to: *no,
                    offset: emitter.a.position(),
                    kind: LoopEdgeKind::BranchFalse,
                });
                emitter.a.jmp(label(*no)?).map_err(asm_error)?;
            }
            Tail::Trap => {
                if !proof.block_unreachable(&source.name, block_id) {
                    return Err(error("source trap not independently proved dead"));
                }
                emitter.a.trap().map_err(asm_error)?;
            }
        }
    }
    let (emission, body) = if selected {
        let (emission, body) =
            emitter.finish_selected(block_offsets, plan.result, FunctionId::new(plan.function))?;
        (emission, Some(body))
    } else {
        (emitter.finish(block_offsets, plan.result)?, None)
    };

    Ok((emission, edges, body))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::Statement;

    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let parsed = rable_syntax::parse(source).map_err(|why| format!("{why:?}"))?;
        let mir = rable_mir::lower(&parsed).map_err(|why| format!("{why:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof unavailable".into())
    }

    fn contains(bytes: &[u8], sequence: &[u8]) -> bool {
        bytes
            .windows(sequence.len())
            .any(|window| window == sequence)
    }

    fn branches_to(emission: &WidthEmission, guard: GuardEmission, cc: u8, target: usize) -> usize {
        emission.bytes[guard.start..guard.end]
            .windows(6)
            .enumerate()
            .filter(|(index, window)| {
                if window[..2] != [0x0f, cc] {
                    return false;
                }
                let disp = i32::from_le_bytes(window[2..6].try_into().unwrap());
                (guard.start + index + 6) as i64 + i64::from(disp) == target as i64
            })
            .count()
    }

    fn check_metadata(proof: &VerifiedProgram, text: &WidthEmission) {
        assert_eq!(
            text.block_offsets.len(),
            proof.program().functions[0].blocks.len()
        );
        assert!(text.block_offsets.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(
            text.block_offsets
                .iter()
                .all(|&offset| offset < text.bytes.len())
        );
        assert_eq!(text.frame_bytes % 16, 0);
        assert!(text.check_sites.iter().all(|check| {
            proof.check_proved("main", check.site.id) && check.offset < text.bytes.len()
        }));
        for guard in &text.guards {
            assert!(guard.start <= guard.end && guard.end <= text.bytes.len());
            assert!(
                text.check_sites
                    .iter()
                    .any(|check| check.site == guard.site && check.offset <= guard.start)
            );
            if guard.machine_guard {
                let trap = text.trap_offset.expect("machine guard requires trap");
                assert_eq!(&text.bytes[trap..trap + 2], &[0x0f, 0x0b]);
            }
        }
        if let Some(trap) = text.trap_offset {
            assert_eq!(trap + 2, text.bytes.len());
        }
    }

    #[test]
    fn exact_all_eight_width_checked_multiplication_without_result_mask() {
        for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"] {
            let source = format!(
                "#[verified] #[total] fn main()->{ty} ensures{{result==42}}{{let a:{ty}=6;let b:{ty}=7;return a*b;}}"
            );
            let proof = verify(&source).unwrap();
            let text = emit_width(&proof).unwrap();
            check_metadata(&proof, &text);
            assert!(matches!(text.result, WordKind::Integer { .. }));
            assert_eq!(text.trap_offset, None);
            let guard = text
                .guards
                .iter()
                .find(|guard| guard.site.kind == CheckKind::Overflow)
                .unwrap();
            assert!(!guard.machine_guard);
            assert!(text.bytes[guard.start..guard.end].ends_with(&[0x48, 0x0f, 0xaf, 0xc1]));
        }
    }

    #[test]
    fn exact_shift_guard_and_finite_normalization_before_return() {
        for (source, sequence) in [
            (
                "#[verified] #[total] fn main()->i8 ensures{result==-4}{let a:i8=-8;let c:u64=1;return a>>c;}",
                &[0x48, 0xd3, 0xf8][..],
            ),
            (
                "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=128;let c:u64=1;return a<<c;}",
                &[0x48, 0xd3, 0xe0, 0x48, 0x0f, 0xb6, 0xc0][..],
            ),
        ] {
            let proof = verify(source).unwrap();
            let text = emit_width(&proof).unwrap();
            check_metadata(&proof, &text);
            let trap = text.trap_offset.unwrap();
            let guard = *text
                .guards
                .iter()
                .find(|guard| guard.site.kind == CheckKind::Shift)
                .unwrap();
            assert!(guard.machine_guard);
            let bytes = &text.bytes[guard.start..guard.end];
            assert!(contains(
                bytes,
                &[0x48, 0xb8, 8, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x39, 0xc1]
            ));
            assert_eq!(branches_to(&text, guard, 0x83, trap), 1);
            assert!(bytes.ends_with(sequence));
        }
    }

    #[test]
    fn signed_and_unsigned_division_guards_and_full_word_results() {
        for (source, signed, sequence) in [
            (
                "#[verified] #[total] fn main()->i16 ensures{result==-2}{let a:i16=-7;let b:i16=3;return a/b;}",
                true,
                &[0x48, 0x99, 0x48, 0xf7, 0xf9][..],
            ),
            (
                "#[verified] #[total] fn main()->i32 ensures{result==-1}{let a:i32=-7;let b:i32=3;return a%b;}",
                true,
                &[0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x89, 0xd0][..],
            ),
            (
                "#[verified] #[total] fn main()->u8 ensures{result==2}{let a:u8=7;let b:u8=3;return a/b;}",
                false,
                &[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1][..],
            ),
        ] {
            let proof = verify(source).unwrap();
            let text = emit_width(&proof).unwrap();
            check_metadata(&proof, &text);
            let guard = *text
                .guards
                .iter()
                .find(|guard| guard.site.kind == CheckKind::Division)
                .unwrap();
            assert!(guard.machine_guard);
            let trap = text.trap_offset.unwrap();
            let bytes = &text.bytes[guard.start..guard.end];
            assert!(contains(
                bytes,
                &[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x39, 0xc1]
            ));
            assert_eq!(
                branches_to(&text, guard, 0x84, trap),
                if signed { 2 } else { 1 }
            );
            assert!(bytes.ends_with(sequence));
        }
    }

    #[test]
    fn casts_guard_in_source_order_without_normalization_and_bool_is_exact() {
        for (source, conditions) in [
            (
                "#[verified] #[total] fn main()->u8 ensures{result==5}{let a:i8=5;return cast::<u8>(a);}",
                &[0x8c][..],
            ),
            (
                "#[verified] #[total] fn main()->i8 ensures{result==5}{let a:u16=5;return cast::<i8>(a);}",
                &[0x87][..],
            ),
            (
                "#[verified] #[total] fn main()->i8 ensures{result==-7}{let a:i16=-7;return cast::<i8>(a);}",
                &[0x8c, 0x8f][..],
            ),
            (
                "#[verified] #[total] fn main()->i16 ensures{result==5}{let a:i8=5;return cast::<i16>(a);}",
                &[][..],
            ),
        ] {
            let proof = verify(source).unwrap();
            let text = emit_width(&proof).unwrap();
            check_metadata(&proof, &text);
            let guard = *text
                .guards
                .iter()
                .find(|guard| guard.site.kind == CheckKind::Overflow)
                .unwrap();
            if conditions.is_empty() {
                assert!(!guard.machine_guard);
                assert_eq!(guard.start, guard.end);
            } else {
                assert!(guard.machine_guard);
                let trap = text.trap_offset.unwrap();
                for &cc in conditions {
                    assert_eq!(branches_to(&text, guard, cc, trap), 1);
                }
                assert_eq!(guard.end - guard.start, 19 * conditions.len());
            }
        }
        let proof=verify("#[verified] #[total] fn main()->bool ensures{result==true}{let a:i8=-1;let b:i8=1;return a<b;}").unwrap();
        let text = emit_width(&proof).unwrap();
        check_metadata(&proof, &text);
        assert_eq!(text.result, WordKind::Bool);
        assert!(contains(
            &text.bytes,
            &[0x0f, 0x9c, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
        ));
    }

    #[test]
    fn exact_guarded_negation_and_finite_not_without_masking_checked_result() {
        let proof =
            verify("#[verified] #[total] fn main()->i8 ensures{result==-3}{let a:i8=3;return -a;}")
                .unwrap();
        let text = emit_width(&proof).unwrap();
        check_metadata(&proof, &text);
        let guard = *text
            .guards
            .iter()
            .find(|guard| guard.site.kind == CheckKind::Overflow)
            .unwrap();
        assert_eq!(
            branches_to(&text, guard, 0x84, text.trap_offset.unwrap()),
            1
        );
        assert!(text.bytes[guard.start..guard.end].ends_with(&[0x48, 0x29, 0xc8]));
        let proof =
            verify("#[verified] #[total] fn main()->i8 ensures{result==-1}{let a:i8=0;return ~a;}")
                .unwrap();
        let text = emit_width(&proof).unwrap();
        check_metadata(&proof, &text);
        assert!(contains(
            &text.bytes,
            &[0x48, 0x31, 0xc8, 0x48, 0x0f, 0xbe, 0xc0]
        ));
        let proof=verify("#[verified] #[total] fn main()->bool ensures{result==true}{let a:bool=false;return !a;}").unwrap();
        let text = emit_width(&proof).unwrap();
        check_metadata(&proof, &text);
        assert!(contains(
            &text.bytes,
            &[0x48, 0xb9, 1, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x31, 0xc8]
        ));
    }

    #[test]
    fn independently_reverified_wrong_check_cannot_enter_width_emission() {
        let proof =
            verify("#[verified] #[total] fn main()->u8 ensures{result==3}{let a:u8=1;return a+2;}")
                .unwrap();
        let mut mir = proof.program().clone();
        let check = mir.functions[0]
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.statements)
            .find(|stmt| {
                matches!(
                    stmt,
                    Statement::Check {
                        kind: CheckKind::Overflow,
                        ..
                    }
                )
            })
            .unwrap();
        let Statement::Check { kind, .. } = check else {
            unreachable!()
        };
        *kind = CheckKind::Assertion;
        if let Some(reverified) = rable_logic::verify(&mir).verified {
            assert!(emit_width(&reverified).is_err());
        }
        assert!(emit_width(&proof).is_ok());
    }

    fn assert_loop_edges(proof: &VerifiedProgram, code: &LoopEmission) {
        use rable_mir::Terminator;
        let source = &proof.program().functions[0];
        let mut expected = Vec::new();
        for (from, block) in source.blocks.iter().enumerate() {
            if proof.block_unreachable("main", from) {
                let offset = code.width.block_offsets[from];
                assert_eq!(&code.width.bytes[offset..offset + 2], &[0x0f, 0x0b]);
                continue;
            }
            match &block.terminator {
                Terminator::Goto(to) => expected.push((from, *to, LoopEdgeKind::Jump)),
                Terminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => {
                    expected.push((from, *then_block, LoopEdgeKind::BranchTrue));
                    expected.push((from, *else_block, LoopEdgeKind::BranchFalse));
                }
                Terminator::Return(_) => {}
                other => panic!("unsupported live source terminator: {other:?}"),
            }
        }
        assert_eq!(
            code.edges
                .iter()
                .map(|edge| (edge.from, edge.to, edge.kind))
                .collect::<Vec<_>>(),
            expected
        );
        for edge in &code.edges {
            let op = match edge.kind {
                LoopEdgeKind::BranchTrue => &[0x0f, 0x85][..],
                LoopEdgeKind::Jump | LoopEdgeKind::BranchFalse => &[0xe9][..],
            };
            let start = edge.offset;
            let displacement = start + op.len();
            let end = displacement + 4;
            assert_eq!(&code.width.bytes[start..displacement], op);
            let delta = i32::from_le_bytes(code.width.bytes[displacement..end].try_into().unwrap());
            let target = end.checked_add_signed(delta as isize).unwrap();
            assert_eq!(target, code.width.block_offsets[edge.to]);
            assert!(start >= code.width.block_offsets[edge.from]);
            if edge.from + 1 < source.blocks.len() {
                assert!(end <= code.width.block_offsets[edge.from + 1]);
            }
        }
        for header in &code.headers {
            assert!(source.blocks[header.block].decreases.is_some());
            assert_eq!(header.dead, proof.block_unreachable("main", header.block));
            for from in &header.backedges {
                assert!(!header.dead);
                assert!(
                    code.edges
                        .iter()
                        .any(|edge| { edge.from == *from && edge.to == header.block })
                );
            }
        }
    }

    #[test]
    fn ranked_loop_text_preserves_original_edges_and_closed_width_gate() {
        let fixtures = [
            "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
            "#[verified] #[total] fn main()->i8 ensures{result==42}{for i:i8 in -2..2 {if i==0 {continue;} if i==1 {break;} let k:i8=i;}return 42;}",
        ];
        for source in fixtures {
            let proof = verify(source).unwrap();
            assert!(emit_width(&proof).is_err());
            let code = emit_loop_width(&proof).unwrap();
            assert_loop_edges(&proof, &code);
            assert_eq!(code.headers.len(), 1);
            assert!(!code.headers[0].backedges.is_empty());
            assert!(!code.width.check_sites.is_empty());
            let again = emit_loop_width(&proof).unwrap();
            assert_eq!(code.width.bytes, again.width.bytes);
            assert_eq!(code.edges, again.edges);
            assert_eq!(code.headers, again.headers);
        }
    }

    #[test]
    fn zero_or_reversed_loop_does_not_invent_live_backedges() {
        let fixtures = [
            "#[verified] #[total] fn main()->u64 ensures{result==42}{for i:i8 in 2..-2 {let k:i8=i;}return 42;}",
            "#[verified] #[total] fn main()->u64 ensures{result==42}{while false invariant{true} decreases{0} {let k:u64=1;}return 42;}",
        ];
        for source in fixtures {
            let proof = verify(source).unwrap();
            let code = emit_loop_width(&proof).unwrap();
            assert_loop_edges(&proof, &code);
            assert_eq!(code.headers.len(), 1);
            assert!(code.headers[0].backedges.is_empty());
        }
        let proof =
            verify("#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}").unwrap();
        assert!(emit_loop_width(&proof).is_err());
        assert!(emit_width(&proof).is_ok());
    }
}

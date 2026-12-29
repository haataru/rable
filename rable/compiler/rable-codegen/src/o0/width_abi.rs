//! Exact full-word transport metadata for the future wide scalar O0 route.
//! No old scalar gate, ELF generation, or public build selection changes.
//! The caller/receiver checks are validation, never truncation or repair.
use super::asm::{FrameLayout, StackSlot};
#[cfg(test)]
use super::word_width::MathValue;
use super::word_width::WordKind;
use rable_logic::VerifiedProgram;
use rable_mir::{Expr, ExprKind, Function, Statement, Ty};

fn err(reason: &str) -> String {
    format!("private width ABI: {reason}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScalarTransport {
    Register6,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    Stack8,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    Stack32,
}
impl ScalarTransport {
    pub(super) const fn limit(self) -> usize {
        match self {
            Self::Register6 => 6,
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::Stack8 => 8,
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::Stack32 => 32,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(test)]
pub(super) struct TransportWord {
    kind: WordKind,
    raw: u64,
}
#[cfg(test)]
impl TransportWord {
    #[cfg(test)]
    pub(super) fn observe(kind: WordKind, raw: u64) -> Result<Self, String> {
        if !kind.canonical(raw) {
            return Err(err("noncanonical full-width word"));
        }
        Ok(Self { kind, raw })
    }
    pub(super) fn from_value(kind: WordKind, value: MathValue) -> Result<Self, String> {
        let raw = kind
            .encode(value)
            .map_err(|why| format!("width word: {why:?}"))?;
        Self::observe(kind, raw)
    }
    pub(super) fn kind(self) -> WordKind {
        self.kind
    }
    pub(super) fn raw(self) -> u64 {
        self.raw
    }
    pub(super) fn value(self) -> Result<MathValue, String> {
        self.kind
            .decode(self.raw)
            .map_err(|why| format!("width word: {why:?}"))
    }
    /// Validate both endpoints, with exact kind and value-bit preservation.
    pub(super) fn require_same(self, kind: WordKind, observed: u64) -> Result<(), String> {
        let other = Self::observe(kind, observed)?;
        if self != other {
            return Err(err("transport changed word kind or value"));
        }
        Ok(())
    }
}

fn kind(ty: &Ty) -> Result<WordKind, String> {
    WordKind::from_ty(ty).map_err(|why| format!("width kind: {why:?}"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct WideParameter {
    pub(super) position: usize,
    pub(super) local: usize,
    pub(super) kind: WordKind,
    pub(super) received_in: StackSlot,
}

/// Frame geometry retained against the original immutable proof function.
/// Only frame roles are issued here: admission still belongs to the sealed
/// exact source closure planner (no recursion, CFG/checks, totality etc.).
#[derive(Debug)]
pub(super) struct WideFrame<'p> {
    source: &'p Function,
    layout: FrameLayout,
    locals: Vec<WordKind>,
    parameters: Vec<WideParameter>,
    result: WordKind,
    scratch_words: usize,
    staging_words: usize,
}
impl<'p> WideFrame<'p> {
    pub(super) fn from_proof(
        proof: &'p VerifiedProgram,
        function: usize,
        scratch_words: usize,
        staging_words: usize,
    ) -> Result<Self, String> {
        let source = proof
            .program()
            .functions
            .get(function)
            .ok_or_else(|| err("source function absent"))?;
        Self::new(source, scratch_words, staging_words)
    }
    /// Shape-only constructor. A verified flag on a raw Function does not
    /// authorize machine generation; callers that admit code use from_proof.
    pub(super) fn new(
        source: &'p Function,
        scratch_words: usize,
        staging_words: usize,
    ) -> Result<Self, String> {
        Self::new_for_transport(
            source,
            scratch_words,
            staging_words,
            ScalarTransport::Register6,
        )
    }
    #[cfg(any(test, feature = "own-o0-line-model"))]
    pub(super) fn from_line(
        line: &super::line_callback_plan::ScalarLine<'p>,
        id: usize,
        scratch_words: usize,
        staging_words: usize,
    ) -> Result<Self, String> {
        let f = line.frame(id)?;
        if !std::ptr::eq(f.source, &line.plan().ordinary.program().functions[id])
            || scratch_words < line.scratch_words(id)?
        {
            return Err(err("exact selected line frame/contract scratch differs"));
        }
        Self::new_frame(
            f.source,
            scratch_words,
            staging_words,
            true,
            ScalarTransport::Register6,
        )
    }
    pub(super) fn new_for_transport(
        source: &'p Function,
        scratch_words: usize,
        staging_words: usize,
        transport: ScalarTransport,
    ) -> Result<Self, String> {
        Self::new_frame(source, scratch_words, staging_words, false, transport)
    }
    fn new_frame(
        source: &'p Function,
        scratch_words: usize,
        staging_words: usize,
        exact_line: bool,
        transport: ScalarTransport,
    ) -> Result<Self, String> {
        if exact_line && transport != ScalarTransport::Register6 {
            return Err(err("line frame retains original six-word transport"));
        }
        let limit = transport.limit();
        if !source.verified
            || !source.total
            || source.blocks.is_empty()
            || source.entry >= source.blocks.len()
            || source.params.len() > limit
            || staging_words > limit
            || (!exact_line
                && (source
                    .requires
                    .iter()
                    .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
                    || (source.name == "main" && !source.params.is_empty())))
        {
            return Err(err("function outside restricted wide scalar shape"));
        }
        let locals = source
            .locals
            .iter()
            .map(|local| kind(&local.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let result = kind(&source.ret)?;
        let words = locals
            .len()
            .checked_add(scratch_words)
            .and_then(|n| n.checked_add(staging_words))
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("combined word bank budget exceeded"))?;
        let outgoing = staging_words.saturating_sub(6);
        // Keep all evaluation/staging homes at their original offsets.
        // Padding is before the outgoing bank; argument 6 is at pre-CALL RSP.
        let words = words
            .checked_add(outgoing)
            .map(|n| {
                if outgoing == 0 {
                    n
                } else {
                    n.next_multiple_of(2)
                }
            })
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("outgoing stack word bank budget exceeded"))?;
        let layout =
            FrameLayout::new(words).map_err(|why| format!("O0 assembler frame: {why:?}"))?;
        if layout.slot_count() != words || layout.frame_bytes() as usize != words.div_ceil(2) * 16 {
            return Err(err("assembler frame extent differs from word banks"));
        }
        for index in 0..words {
            let slot = layout
                .slot(index)
                .map_err(|why| format!("O0 assembler slot: {why:?}"))?;
            if slot.displacement() != -((index as i32 + 1) * 8) {
                return Err(err("assembler role displacement differs"));
            }
        }
        let mut parameters = Vec::new();
        for (position, &local) in source.params.iter().enumerate() {
            let decl = source
                .locals
                .get(local)
                .ok_or_else(|| err("parameter local absent"))?;
            if decl.mutable || parameters.iter().any(|p: &WideParameter| p.local == local) {
                return Err(err("mutable or repeated parameter ID"));
            }
            parameters.push(WideParameter {
                position,
                local,
                kind: locals[local],
                received_in: layout
                    .slot(local)
                    .map_err(|why| format!("O0 parameter slot: {why:?}"))?,
            });
        }
        Ok(Self {
            source,
            layout,
            locals,
            parameters,
            result,
            scratch_words,
            staging_words,
        })
    }
    pub(super) fn source(&self) -> &'p Function {
        self.source
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn parameters(&self) -> &[WideParameter] {
        &self.parameters
    }
    pub(super) fn result(&self) -> WordKind {
        self.result
    }
    pub(super) fn local_words(&self) -> usize {
        self.locals.len()
    }
    pub(super) fn scratch_words(&self) -> usize {
        self.scratch_words
    }
    pub(super) fn staging_words(&self) -> usize {
        self.staging_words
    }
    pub(super) fn activation_bytes(&self) -> usize {
        self.layout.frame_bytes() as usize + 16
    }
    pub(super) fn local_kind(&self, local: usize) -> Result<WordKind, String> {
        self.locals
            .get(local)
            .copied()
            .ok_or_else(|| err("local outside role bank"))
    }
    fn slot(&self, index: usize) -> Result<StackSlot, String> {
        self.layout
            .slot(index)
            .map_err(|why| format!("O0 frame slot: {why:?}"))
    }
    pub(super) fn local(&self, local: usize) -> Result<StackSlot, String> {
        self.local_kind(local)?;
        self.slot(local)
    }
    #[cfg(any(test, feature = "own-o0-line-model"))]
    pub(super) fn scratch(&self, index: usize) -> Result<StackSlot, String> {
        if index >= self.scratch_words {
            return Err(err("scratch outside role bank"));
        }
        self.slot(self.locals.len() + index)
    }
    pub(super) fn staging(&self, position: usize) -> Result<StackSlot, String> {
        if position >= self.staging_words {
            return Err(err("staging outside role bank"));
        }
        self.slot(self.locals.len() + self.scratch_words + position)
    }
    pub(super) fn outgoing(&self, position: usize) -> Result<StackSlot, String> {
        if position < 6 || position >= self.staging_words {
            return Err(err("outgoing position outside stack bank"));
        }
        let index = self
            .layout
            .slot_count()
            .checked_sub(1 + (position - 6))
            .ok_or_else(|| err("outgoing stack slot underflow"))?;
        if index < self.locals.len() + self.scratch_words + self.staging_words {
            return Err(err("outgoing stack slot aliases local/scratch/staging"));
        }
        self.slot(index)
    }
    #[cfg(test)]
    pub(super) fn observe_local(&self, local: usize, raw: u64) -> Result<TransportWord, String> {
        TransportWord::observe(self.local_kind(local)?, raw)
    }
    #[cfg(test)]
    pub(super) fn observe_result(&self, raw: u64) -> Result<TransportWord, String> {
        TransportWord::observe(self.result, raw)
    }
}

#[derive(Debug)]
pub(super) struct WideArgument<'p> {
    pub(super) position: usize,
    pub(super) actual: &'p Expr,
    pub(super) formal: usize,
    pub(super) kind: WordKind,
    pub(super) staged_in: StackSlot,
    pub(super) received_in: StackSlot,
}
impl WideArgument<'_> {
    /// Called by an independent execution validator on actual staged, register,
    /// and callee ingress store words, not inferred from planned metadata.
    #[cfg(test)]
    pub(super) fn observe(
        &self,
        staged: u64,
        register: u64,
        ingress: u64,
    ) -> Result<TransportWord, String> {
        let observed = TransportWord::observe(self.kind, staged)?;
        observed.require_same(self.kind, register)?;
        observed.require_same(self.kind, ingress)?;
        Ok(observed)
    }
}

/// Exact source call sites are bound by block/statement and function
/// references. The containing closure must still check both function
/// identities against its *same* original sealed proof program.
#[derive(Debug)]
pub(super) struct WideCall<'p> {
    pub(super) caller: &'p Function,
    pub(super) callee: &'p Function,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) arguments: Vec<WideArgument<'p>>,
    pub(super) destination: usize,
    pub(super) result: WordKind,
    pub(super) result_slot: StackSlot,
}
impl<'p> WideCall<'p> {
    pub(super) fn new(
        caller: &WideFrame<'p>,
        callee: &WideFrame<'p>,
        block: usize,
        statement: usize,
    ) -> Result<Self, String> {
        let op = caller
            .source
            .blocks
            .get(block)
            .and_then(|b| b.statements.get(statement))
            .ok_or_else(|| err("source call site absent"))?;
        let Statement::Call {
            dest,
            function,
            args,
        } = op
        else {
            return Err(err("site not a stored source call"));
        };
        if function != &callee.source.name
            || function == "main"
            || args.len() != callee.parameters.len()
            || caller.local_kind(*dest)? != callee.result
        {
            return Err(err("call target, arity or destination kind differs"));
        }
        let mut arguments = Vec::with_capacity(args.len());
        for (actual, formal) in args.iter().zip(&callee.parameters) {
            if actual.ty != callee.source.locals[formal.local].ty
                || kind(&actual.ty)? != formal.kind
            {
                return Err(err("actual/formal exact scalar kind differs"));
            }
            arguments.push(WideArgument {
                position: formal.position,
                actual,
                formal: formal.local,
                kind: formal.kind,
                staged_in: caller.staging(formal.position)?,
                received_in: formal.received_in,
            });
        }
        Ok(Self {
            caller: caller.source,
            callee: callee.source,
            block,
            statement,
            arguments,
            destination: *dest,
            result: callee.result,
            result_slot: caller.local(*dest)?,
        })
    }
    #[cfg(test)]
    pub(super) fn observe_result(
        &self,
        callee_result: u64,
        rax: u64,
        caller_store: u64,
    ) -> Result<TransportWord, String> {
        let observed = TransportWord::observe(self.result, callee_result)?;
        observed.require_same(self.result, rax)?;
        observed.require_same(self.result, caller_store)?;
        Ok(observed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::{BasicBlock, Local, Terminator};

    fn function(name: &str, types: &[Ty], ret: Ty) -> Function {
        Function {
            name: name.into(),
            locals: types
                .iter()
                .enumerate()
                .map(|(i, ty)| Local {
                    name: format!("v{i}"),
                    ty: ty.clone(),
                    mutable: false,
                })
                .collect(),
            params: Vec::new(),
            ret,
            entry: 0,
            blocks: vec![BasicBlock {
                statements: Vec::new(),
                terminator: Terminator::Unreachable,
                invariants: Vec::new(),
                decreases: None,
            }],
            requires: Vec::new(),
            ensures: Vec::new(),
            total: true,
            verified: true,
        }
    }
    #[test]
    fn exact_word_roles_and_independent_geometry() {
        let types = [
            Ty::U8,
            Ty::I8,
            Ty::U16,
            Ty::I16,
            Ty::U32,
            Ty::I32,
            Ty::U64,
            Ty::I64,
            Ty::Bool,
        ];
        let f = function("main", &types, Ty::I16);
        let frame = WideFrame::new(&f, 4, 6).unwrap();
        assert_eq!(frame.local_words(), 9);
        assert_eq!(frame.scratch_words(), 4);
        assert_eq!(frame.staging_words(), 6);
        assert_eq!(frame.layout().frame_bytes(), 160);
        assert_eq!(frame.activation_bytes(), 176);
        assert!(std::ptr::eq(frame.source(), &f));
        for (i, ty) in types.iter().enumerate() {
            assert_eq!(frame.local_kind(i).unwrap(), kind(ty).unwrap());
            assert_eq!(frame.local(i).unwrap().displacement(), -8 * (i as i32 + 1));
        }
        assert_eq!(frame.scratch(0).unwrap().displacement(), -80);
        assert_eq!(frame.staging(0).unwrap().displacement(), -112);
        assert!(frame.local(9).is_err());
        assert!(frame.scratch(4).is_err());
        assert!(frame.staging(6).is_err());
        assert!(WideFrame::new(&f, usize::MAX, 6).is_err());
        assert!(WideFrame::new(&f, 0, 7).is_err());
        assert_eq!(frame.result(), kind(&Ty::I16).unwrap());
        assert_eq!(
            frame.observe_local(1, u64::MAX).unwrap().value().unwrap(),
            MathValue::Integer(-1)
        );
        assert!(frame.observe_local(1, 255).is_err());
        assert!(frame.observe_local(8, 2).is_err());
        assert!(frame.observe_result(65535).is_err());
    }
    #[test]
    fn full_word_checks_reject_dirty_high_bits_and_kind_swaps() {
        let i8word = kind(&Ty::I8).unwrap();
        let signed = TransportWord::from_value(i8word, MathValue::Integer(-128)).unwrap();
        assert_eq!(signed.kind(), i8word);
        assert_eq!(signed.raw(), (-128i64) as u64);
        assert!(signed.require_same(i8word, 128).is_err());
        assert!(
            signed
                .require_same(kind(&Ty::I16).unwrap(), signed.raw())
                .is_err()
        );
        for (ty, bad) in [
            (Ty::U8, 256),
            (Ty::I8, 128),
            (Ty::U16, 65536),
            (Ty::I16, 32768),
            (Ty::U32, 1 << 32),
            (Ty::I32, 1 << 31),
            (Ty::Bool, 2),
        ] {
            assert!(TransportWord::observe(kind(&ty).unwrap(), bad).is_err());
        }
    }
    #[test]
    fn exact_order_frame_transport_and_negative_ingress() {
        let types = [Ty::I8, Ty::U16, Ty::Bool, Ty::U64, Ty::I32, Ty::I64];
        let mut callee = function("helper", &types, Ty::I16);
        callee.params = vec![2, 0, 5, 1, 4, 3];
        let mut caller = function("main", &[Ty::I16], Ty::I16);
        let args = callee
            .params
            .iter()
            .map(|&id| Expr {
                ty: types[id].clone(),
                kind: if types[id] == Ty::Bool {
                    ExprKind::Bool(true)
                } else {
                    ExprKind::Int(0)
                },
            })
            .collect();
        caller.blocks[0].statements.push(Statement::Call {
            dest: 0,
            function: "helper".into(),
            args,
        });
        let cf = WideFrame::new(&caller, 4, 6).unwrap();
        let hf = WideFrame::new(&callee, 2, 0).unwrap();
        assert_eq!(
            hf.parameters().iter().map(|p| p.local).collect::<Vec<_>>(),
            [2, 0, 5, 1, 4, 3]
        );
        let call = WideCall::new(&cf, &hf, 0, 0).unwrap();
        assert!(std::ptr::eq(call.caller, &caller));
        assert!(std::ptr::eq(call.callee, &callee));
        assert_eq!(
            (
                call.block,
                call.statement,
                call.destination,
                call.result_slot.displacement()
            ),
            (0, 0, 0, -8)
        );
        let words = [
            1,
            (-128i64) as u64,
            i64::MIN as u64,
            65535,
            (-7i64) as u64,
            u64::MAX,
        ];
        for (i, (argument, raw)) in call.arguments.iter().zip(words).enumerate() {
            assert_eq!(argument.position, i);
            assert_eq!(argument.actual.ty, types[argument.formal]);
            assert_eq!(argument.staged_in, cf.staging(i).unwrap());
            assert_eq!(argument.received_in, hf.local(argument.formal).unwrap());
            assert_eq!(argument.observe(raw, raw, raw).unwrap().raw(), raw);
            assert!(argument.observe(raw, raw ^ 1, raw).is_err());
            assert!(argument.observe(raw, raw, raw ^ 1).is_err());
        }
        assert!(call.arguments[1].observe(128, 128, 128).is_err());
        let signed = (-32768i64) as u64;
        assert_eq!(
            call.observe_result(signed, signed, signed).unwrap().raw(),
            signed
        );
        assert!(call.observe_result(signed, signed, 32768).is_err());
        assert!(WideCall::new(&cf, &hf, 0, 1).is_err());
        let mut wrong = callee.clone();
        wrong.locals[0].ty = Ty::U8;
        let wrong_frame = WideFrame::new(&wrong, 0, 0).unwrap();
        assert!(WideCall::new(&cf, &wrong_frame, 0, 0).is_err());
        let mut wrong = callee.clone();
        wrong.params = vec![0, 0];
        assert!(WideFrame::new(&wrong, 0, 0).is_err());
    }
    #[test]
    fn sealed_source_retains_exact_function_identity() {
        let parsed = rable_syntax::parse(
            r#"
#[verified] #[total] fn main()->u64 ensures {result==42} { return 42; }
"#,
        )
        .unwrap();
        let program = rable_mir::lower(&parsed).unwrap();
        let proof = rable_logic::verify(&program).verified.unwrap();
        let frame = WideFrame::from_proof(&proof, 0, 1, 0).unwrap();
        assert!(std::ptr::eq(frame.source(), &proof.program().functions[0]));
        assert_eq!(frame.observe_result(42).unwrap().raw(), 42);
        assert!(WideFrame::from_proof(&proof, 1, 0, 0).is_err());
    }
}

//! Test-only ordinary scalar companion for a future common resource graph.
//! The companion is an object, not an executable or publication token. Its
//! exact ordinary MIR must be covered by an actual VerifiedProgram.
use super::*;
use cranelift_codegen::ir::{
    AbiParam, Inst, InstBuilder, TrapCode, Value, condcodes::IntCC, types::I64,
};
use cranelift_module::FuncId;

pub(super) const SYMBOL: &str = "rable_entry_scalar";
const TRAP: TrapCode = TrapCode::unwrap_user(1);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Word {
    U8,
    U64,
    Bool,
}
impl Word {
    fn from_ty(ty: &Ty) -> Result<Self, String> {
        match ty {
            Ty::U8 => Ok(Self::U8),
            Ty::U64 => Ok(Self::U64),
            Ty::Bool => Ok(Self::Bool),
            _ => Err("unsupported mixed scalar word type".into()),
        }
    }

    fn require(self, b: &mut FunctionBuilder<'_>, value: Value) {
        let upper = match self {
            Self::U8 => 255,
            Self::Bool => 1,
            Self::U64 => return,
        };
        let ok = b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThanOrEqual, value, upper);
        b.ins().trapz(ok, TRAP);
    }

    fn canonical(self, value: u64) -> bool {
        match self {
            Self::U8 => value <= u64::from(u8::MAX),
            Self::U64 => true,
            Self::Bool => value <= 1,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ScalarAbi {
    params: Vec<Word>,
    result: Word,
}
impl ScalarAbi {
    fn exact(function: &Function) -> Result<Self, String> {
        if function.params.len() > 2 || function.name == "main" {
            return Err("unsupported mixed scalar register ABI or entry target".into());
        }
        let params = function
            .params
            .iter()
            .map(|&id| {
                let local = function
                    .locals
                    .get(id)
                    .ok_or("missing mixed scalar parameter")?;
                if local.mutable {
                    return Err("mutable mixed scalar parameter".into());
                }
                Word::from_ty(&local.ty)
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            params,
            result: Word::from_ty(&function.ret)?,
        })
    }

    fn signature(&self) -> ir::Signature {
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![AbiParam::new(I64); self.params.len()];
        // Normal SystemV returns: status in RAX, value in RDX. No address,
        // implicit sret, owner token or pointer crosses this boundary.
        signature.returns = vec![AbiParam::new(I64); 2];
        signature
    }

    fn emit_call(
        &self,
        symbol: &str,
        module: &mut ObjectModule,
        b: &mut FunctionBuilder<'_>,
        args: &[Value],
        location: ir::SourceLoc,
    ) -> Result<(FuncId, Inst, Value), String> {
        // The fixed symbol is derived from the exact selected companion.
        // No outside FuncRef with the same ABI can be substituted.
        let declaration = module
            .declare_function(symbol, Linkage::Import, &self.signature())
            .map_err(|why| why.to_string())?;
        let callee = module.declare_func_in_func(declaration, b.func);
        // Compiler-generated closed object in the same static image.
        b.func.dfg.ext_funcs[callee].colocated = true;
        let signature = &b.func.dfg.signatures[b.func.dfg.ext_funcs[callee].signature];
        if args.len() != self.params.len() || *signature != self.signature() {
            return Err("mixed scalar call signature mismatch".into());
        }
        for (&ty, &value) in self.params.iter().zip(args) {
            if b.func.dfg.value_type(value) != I64 {
                return Err("mixed scalar call requires one full word per argument".into());
            }
            ty.require(b, value);
        }
        b.set_srcloc(location);
        let call = b.ins().call(callee, args);
        b.set_srcloc(ir::SourceLoc::default());
        let [status, value] = b.inst_results(call) else {
            return Err("mixed scalar call returned wrong word count".into());
        };
        let (status, value) = (*status, *value);
        let ok = b.ins().icmp_imm(IntCC::Equal, status, 0);
        b.ins().trapz(ok, TRAP);
        self.result.require(b, value);
        Ok((declaration, call, value))
    }
}

// This private component alone has no authority over a resource graph. The
// common source selector must supply the exact pure MIR projection and
// resolved pure index; no call-site authority follows from emission alone.
struct ScalarCompanion<'a> {
    proof: &'a VerifiedProgram,
    index: usize,
    abi: ScalarAbi,
    object: Vec<u8>,
}

use rable_logic::canonical_pure::VerifiedCanonicalPure;
use rable_mir::{
    canonical_program::{BodyKind, CallKind, CallSite, CanonicalProgram},
    resource_execution::{
        CanonicalExecutionPlan, CanonicalInstruction, PureCallPlan, ScalarOperand,
    },
    resource_program as rp,
};

impl Word {
    fn from_resource(ty: rp::ScalarType) -> Self {
        match ty {
            rp::ScalarType::U8 => Self::U8,
            rp::ScalarType::U64 => Self::U64,
            rp::ScalarType::Bool => Self::Bool,
        }
    }
}

// Shared structural binding for a stored ordinary call. It does not emit
// any code or establish a resource proof. The caller must bind the exact
// immutable canonical graph and ordinary proof separately.
struct ValidatedScalarSite {
    ordinary_index: usize,
    arguments: Vec<rp::Operand>,
    destination: usize,
    planned: PureCallPlan,
    abi: ScalarAbi,
}

fn validate_scalar_site(
    source: &CanonicalProgram,
    plan: &CanonicalExecutionPlan<'_>,
    site: CallSite,
) -> Result<ValidatedScalarSite, String> {
    if !std::ptr::eq(plan.source(), source)
        || site.kind != CallKind::ResourceToPure
        || !source.calls().contains(&site)
    {
        return Err("mixed scalar site is outside exact canonical source/role plan".into());
    }
    let function = source
        .functions()
        .get(site.callee)
        .ok_or("mixed companion function absent")?;
    let index = source
        .pure_function_index(site.callee)
        .ok_or("mixed companion is not ordinary MIR")?;
    if function.id() != site.callee || function.body() != (BodyKind::Pure { mir_index: index }) {
        return Err("mixed companion global source identity differs".into());
    }
    let caller = source
        .resource_function(site.caller)
        .ok_or("mixed scalar caller is not resource CFG")?;
    let op = caller
        .blocks
        .get(site.block)
        .and_then(|b| b.ops.get(site.operation));
    let Some(rp::ResourceOp::Call {
        callee,
        args,
        dest: rp::CallDest::Scalar(destination),
    }) = op
    else {
        return Err("mixed scalar site does not bind exact scalar call".into());
    };
    if *callee != site.callee {
        return Err("mixed scalar site resolved call identity differs".into());
    }
    let Some(CanonicalInstruction::PureCall(planned)) = plan
        .frame(site.caller)
        .and_then(|frame| frame.blocks.get(site.block))
        .and_then(|block| block.instructions.get(site.operation))
    else {
        return Err("mixed scalar call missing exact planned role boundary".into());
    };
    if planned.site != site
        || planned.dest.index() != *destination
        || planned.args.len() != args.len()
    {
        return Err("mixed scalar call and planned boundary identity differ".into());
    }
    let word_of_local = |id: usize| match caller.locals.get(id).map(|local| local.kind) {
        Some(rp::LocalKind::Scalar(ty)) => Ok(Word::from_resource(ty)),
        _ => Err("mixed scalar boundary cannot carry owner or borrow"),
    };
    let mut arguments = Vec::new();
    let mut words = Vec::new();
    for (arg, planned_operand) in args.iter().zip(&planned.args) {
        let rp::CallArg::Scalar(value) = *arg else {
            return Err("mixed scalar call cannot carry an ownership binding".into());
        };
        words.push(match value {
            rp::Operand::Local(id) => word_of_local(id)?,
            rp::Operand::U8(_) => Word::U8,
            rp::Operand::U64(_) => Word::U64,
            rp::Operand::Bool(_) => Word::Bool,
        });
        if !match (value, planned_operand) {
            (rp::Operand::Local(a), ScalarOperand::Slot(b)) => a == b.index(),
            (rp::Operand::U8(a), ScalarOperand::U8(b)) => a == *b,
            (rp::Operand::U64(a), ScalarOperand::U64(b)) => a == *b,
            (rp::Operand::Bool(a), ScalarOperand::Bool(b)) => a == *b,
            _ => false,
        } {
            return Err("mixed scalar planned operand differs from exact source operand".into());
        }
        arguments.push(value);
    }
    let selected = source
        .pure_program()
        .functions
        .get(index)
        .ok_or("mixed ordinary function absent")?;
    let checked = rable_mir::freestanding_scalar_entry(source.pure_program(), function.name())?;
    let abi = ScalarAbi::exact(selected)?;
    if !std::ptr::eq(selected, checked)
        || selected.name != function.name()
        || abi.params != words
        || abi.result != word_of_local(*destination)?
        || planned
            .params
            .iter()
            .copied()
            .map(Word::from_resource)
            .collect::<Vec<_>>()
            != words
        || Word::from_resource(planned.result) != abi.result
    {
        return Err("mixed companion call operand/result ABI differs".into());
    }
    Ok(ValidatedScalarSite {
        ordinary_index: index,
        arguments,
        destination: *destination,
        planned: planned.clone(),
        abi,
    })
}

// First private bridge admission binds one *stored* call in the same source
// catalog. It deliberately does not choose a call by name or by comparing
// signatures alone. This is the ordinary companion's authority only, not a
// proof of the resource histories or permission to link a mixed executable.
pub(super) struct BoundCanonicalCompanion<'source, 'proof> {
    source: &'source CanonicalProgram,
    verified: &'proof VerifiedCanonicalPure<'source>,
    site: CallSite,
    arguments: Vec<rp::Operand>,
    destination: usize,
    planned: PureCallPlan,
    ordinary: ScalarCompanion<'proof>,
}
impl<'source, 'proof> BoundCanonicalCompanion<'source, 'proof> {
    pub(super) fn prepare(
        verified: &'proof VerifiedCanonicalPure<'source>,
        plan: &CanonicalExecutionPlan<'source>,
    ) -> Result<Self, String> {
        let source = verified.graph();
        if !std::ptr::eq(plan.source(), source) {
            return Err(
                "mixed companion role plan is not bound to the exact verified canonical source"
                    .into(),
            );
        }
        source
            .check_reconstruction()
            .map_err(|why| format!("exact mixed source reconstruction: {why:?}"))?;
        let sites = source
            .calls()
            .iter()
            .filter(|site| site.kind == CallKind::ResourceToPure)
            .copied()
            .collect::<Vec<_>>();
        let [site] = sites.as_slice() else {
            return Err(
                "first mixed native bridge requires exactly one stored cross-domain call".into(),
            );
        };
        let site = *site;
        // The first caller is the resource entry. No assumptions about other
        // resource frames or reachability grant native authority here.
        if site.caller != source.entry_id() {
            return Err("first mixed scalar bridge requires direct resource entry caller".into());
        }
        let binding = validate_scalar_site(source, plan, site)?;
        let ordinary = ScalarCompanion::prepare(
            source.pure_program(),
            verified.ordinary_proof(),
            binding.ordinary_index,
        )?;
        if ordinary.abi != binding.abi {
            return Err("ordinary emitted ABI differs from canonical role binding".into());
        }
        Ok(Self {
            source,
            verified,
            site,
            arguments: binding.arguments,
            destination: binding.destination,
            planned: binding.planned,
            ordinary,
        })
    }

    pub(super) fn object(&self) -> &[u8] {
        &self.ordinary.object
    }

    /// Only the exact canonical role call approved with this companion can
    /// select its immutable ordinary object. The caller still loads actual
    /// runtime scalar words from those roles, never reference values.
    pub(super) fn call_for_plan(
        &self,
        planned: &PureCallPlan,
        module: &mut ObjectModule,
        b: &mut FunctionBuilder<'_>,
        args: &[Value],
        location: ir::SourceLoc,
    ) -> Result<(FuncId, Inst, Value), String> {
        if planned != &self.planned {
            return Err("mixed native call differs from exact bound scalar plan".into());
        }
        self.ordinary.call(module, b, args, location)
    }

    fn reference(&self, args: &[u64]) -> Result<u64, String> {
        use rable_semantics::byte_vec::Value;
        if args.len() != self.ordinary.abi.params.len() {
            return Err("mixed canonical reference arity differs".into());
        }
        let typed = self
            .ordinary
            .abi
            .params
            .iter()
            .zip(args)
            .map(|(&ty, &word)| {
                if !ty.canonical(word) {
                    return Err("noncanonical mixed reference word");
                }
                Ok(match ty {
                    Word::U8 => Value::U8(word as u8),
                    Word::U64 => Value::U64(word),
                    Word::Bool => Value::Bool(word == 1),
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let evaluated = self
            .verified
            .evaluate_call(self.site, &typed, 100_000)
            .map_err(|why| format!("mixed canonical reference: {why:?}"))?;
        if evaluated.site != self.site || evaluated.arguments != typed || evaluated.used_fuel == 0 {
            return Err("mixed canonical reference site or metering differs".into());
        }
        let word = match (self.ordinary.abi.result, evaluated.result) {
            (Word::U8, Value::U8(n)) => u64::from(n),
            (Word::U64, Value::U64(n)) => n,
            (Word::Bool, Value::Bool(b)) => u64::from(b),
            _ => return Err("mixed canonical reference result type differs".into()),
        };
        if self.ordinary.reference(args)? != word {
            return Err("mixed ordinary transport reference disagreement".into());
        }
        Ok(word)
    }
}

/// The first bounded multi-frame source whose nested resource proof covers
/// actual owner transfer, a retained peer, a shared borrow and three stored
/// ordinary call sites (two distinct ordinary roots).
pub(super) const NESTED_SOURCE: &str =
    include_str!("../../rable-semantics/tests/fixtures/canonical_resource_nested.rb");

/// There is no externally supplied symbol name at an ordinary boundary.
/// Distinct canonical source-global roots select distinct checked wrappers.
pub(super) fn nested_wrapper(global: usize) -> Result<String, String> {
    if global >= 64 {
        return Err("nested ordinary global identity outside bound".into());
    }
    Ok(format!("rable_entry_scalar_{global}"))
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RootCompanion {
    ordinary_index: usize,
    abi: ScalarAbi,
    symbol: String,
}

/// Private object only, bound to every stored ordinary call in the same
/// exact source and its immutable pure proof. Ordinary bodies are lowered
/// exactly once in one object for the union of the reachable closures. No
/// fabricated resource frames, separate duplicate ordinary objects, or
/// native resource/link authority are provided by this component.
pub(super) struct BoundCanonicalCompanions<'source, 'proof> {
    source: &'source CanonicalProgram,
    verified: &'proof VerifiedCanonicalPure<'source>,
    bindings: Vec<ValidatedScalarSite>,
    roots: BTreeMap<usize, RootCompanion>,
    object: Vec<u8>,
}
impl<'source, 'proof> BoundCanonicalCompanions<'source, 'proof> {
    pub(super) fn prepare(
        verified: &'proof VerifiedCanonicalPure<'source>,
        plan: &CanonicalExecutionPlan<'source>,
    ) -> Result<Self, String> {
        let source = verified.graph();
        if source.source() != NESTED_SOURCE
            || !std::ptr::eq(plan.source(), source)
            || verified.ordinary_proof().program() != source.pure_program()
            || plan.entry() != 4
            || plan.frames().count() != 3
        {
            return Err("nested ordinary companion requires exact fixed canonical source, role plan and pure proof".into());
        }
        source
            .check_reconstruction()
            .map_err(|why| format!("nested canonical reconstruction: {why:?}"))?;
        let sites = source
            .calls()
            .iter()
            .filter(|site| site.kind == CallKind::ResourceToPure)
            .copied()
            .collect::<Vec<_>>();
        if sites
            .iter()
            .map(|s| (s.caller, s.callee))
            .collect::<Vec<_>>()
            != [(1, 0), (1, 2), (4, 0)]
        {
            return Err("nested ordinary source cross-domain site inventory differs".into());
        }
        let mut roots = BTreeMap::new();
        let mut bindings = Vec::new();
        for site in sites {
            let binding = validate_scalar_site(source, plan, site)?;
            let root = RootCompanion {
                ordinary_index: binding.ordinary_index,
                abi: binding.abi.clone(),
                symbol: nested_wrapper(site.callee)?,
            };
            if let Some(previous) = roots.insert(site.callee, root.clone())
                && previous != root
            {
                return Err("nested ordinary root selected inconsistent exact ABI".into());
            }
            bindings.push(binding);
        }
        if roots.keys().copied().collect::<Vec<_>>() != [0, 2] {
            return Err("nested ordinary root inventory differs".into());
        }
        let ordinary = source.pure_program();
        let mut union: Option<Graph> = None;
        let mut exports = Vec::new();
        for root in roots.values() {
            let selected = ordinary
                .functions
                .get(root.ordinary_index)
                .ok_or("nested ordinary root MIR absent")?;
            let graph = graph_for_entry(ordinary, selected, true)?;
            if let Some(previous) = union.as_mut() {
                if previous.order != graph.order || previous.edges != graph.edges {
                    return Err(
                        "nested ordinary roots disagree on the exact whole-program call graph"
                            .into(),
                    );
                }
                previous.reachable.extend(graph.reachable);
            } else {
                union = Some(graph);
            }
            exports.push((root.ordinary_index, root.symbol.clone()));
        }
        let union = union.ok_or("nested ordinary closure absent")?;
        if union.reachable != (0..ordinary.functions.len()).collect() {
            return Err("fixed nested ordinary source has an unselected function".into());
        }
        let proof = verified.ordinary_proof();
        let object = object_for_graph_impl(
            ordinary,
            union,
            NativeTarget::ScalarFreestanding,
            |name, id| proof.check_proved(name, id),
            |name, block| proof.block_unreachable(name, block),
            None,
            Some(&exports),
        )?;
        freestanding::validate_scalar_companions(
            &object,
            &exports
                .into_iter()
                .map(|(_, symbol)| symbol)
                .collect::<Vec<_>>(),
        )?;
        Ok(Self {
            source,
            verified,
            bindings,
            roots,
            object,
        })
    }

    pub(super) fn object(&self) -> &[u8] {
        &self.object
    }

    pub(super) fn call_for_plan(
        &self,
        planned: &PureCallPlan,
        module: &mut ObjectModule,
        b: &mut FunctionBuilder<'_>,
        args: &[Value],
        location: ir::SourceLoc,
    ) -> Result<(FuncId, Inst, Value), String> {
        if !std::ptr::eq(self.source, self.verified.graph()) {
            return Err("nested ordinary companion source identity differs".into());
        }
        let binding = self
            .bindings
            .iter()
            .find(|binding| binding.planned == *planned)
            .ok_or("nested ordinary caller attempted an unbound scalar site")?;
        let root = self
            .roots
            .get(&planned.site.callee)
            .ok_or("nested ordinary root absent")?;
        if root.ordinary_index != binding.ordinary_index
            || root.abi != binding.abi
            || root.symbol != nested_wrapper(planned.site.callee)?
        {
            return Err("nested ordinary wrapper identity differs from exact stored call".into());
        }
        root.abi.emit_call(&root.symbol, module, b, args, location)
    }
}
impl<'a> ScalarCompanion<'a> {
    fn prepare(
        ordinary: &Program,
        proof: &'a VerifiedProgram,
        index: usize,
    ) -> Result<Self, String> {
        if ordinary != proof.program() {
            return Err("mixed companion proof differs from exact ordinary projection".into());
        }
        let function = ordinary
            .functions
            .get(index)
            .ok_or("unknown mixed scalar target")?;
        let selected = rable_mir::freestanding_scalar_entry(ordinary, &function.name)?;
        if !std::ptr::eq(function, selected) {
            return Err("mixed scalar target identity differs".into());
        }
        let abi = ScalarAbi::exact(function)?;
        let object = object_for_graph(
            ordinary,
            graph_for_entry(ordinary, selected, true)?,
            NativeTarget::ScalarFreestanding,
            |name, id| proof.check_proved(name, id),
            |name, block| proof.block_unreachable(name, block),
        )?;
        freestanding::validate_scalar(&object)?;
        Ok(Self {
            proof,
            index,
            abi,
            object,
        })
    }

    fn function(&self) -> &Function {
        &self.proof.program().functions[self.index]
    }

    fn reference(&self, args: &[u64]) -> Result<u64, String> {
        if args.len() != self.abi.params.len()
            || self
                .abi
                .params
                .iter()
                .zip(args)
                .any(|(ty, &word)| !ty.canonical(word))
        {
            return Err("mixed scalar call arguments differ from canonical ABI".into());
        }
        let actual = rable_semantics::execute_scalar_entry(
            self.proof.program(),
            &self.function().name,
            args,
            100_000,
        )?;
        if actual.status != 0 || !self.abi.result.canonical(actual.value) {
            return Err("mixed scalar reference returned invalid status or value".into());
        }
        Ok(actual.value)
    }

    /// The caller must pass the exact resolved scalar operands only. Return
    /// the actual CLIF call instruction as well as result so relocation/sidecar
    /// capture can bind the precise call site, not just an import name.
    fn call(
        &self,
        module: &mut ObjectModule,
        b: &mut FunctionBuilder<'_>,
        args: &[Value],
        location: ir::SourceLoc,
    ) -> Result<(FuncId, Inst, Value), String> {
        self.abi.emit_call(SYMBOL, module, b, args, location)
    }
}

// Interleaved global IDs differ from ordinary MIR indices. The ordinary
// nested helper uses multiplication unavailable to the resource CFG.
pub(super) const MIXED_SOURCE: &str = r#"
        #[verified] #[total] fn rate(n:u64)->u64 ensures {result==0||result==73}
        {if n==1{return n*73;}else{return 0;}}
        #[verified] fn main()->u64 effects [Alloc] ensures {result==0||result==73}
        {
            let mut v:Vec<u8>=vec_empty::<u8>();
            let ok:bool=vec_try_reserve(&mut v,1);
            if ok {} else {vec_drop(v);return 0;}
            let pushed:bool=vec_try_push(&mut v,42);
            if pushed {} else {vec_drop(v);return 0;}
            let count:u64=vec_len(&v);
            let code:u64=score(count);
            vec_drop(v);
            return code;
        }
        #[verified] #[total] fn score(n:u64)->u64 ensures {result==0||result==73}
        {return rate(n);}
    "#;

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_object::object::{
        Object, ObjectSection, ObjectSymbol, RelocationTarget, read::elf::ElfFile64,
    };

    const SOURCE: &str = r#"
        #[total] fn nested(x:u8)->u8 ensures{result==x} { return x; }
        #[total] #[verified] fn selected(x:u8, gate:bool)->u8
        ensures{(gate && result==x) || (!gate && result==42)}
        { if gate { return nested(x); } else { return 42; } }
    "#;

    fn parsed(source: &str) -> Program {
        rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap()
    }

    // Only the ordinary bridge is exercised here. This model-only ELF
    // demonstrates real two-register call transport, not mixed graph proof,
    // ownership or syscall support. No process is launched.
    fn caller(companion: &ScalarCompanion<'_>, args: &[u64]) -> Result<Vec<u8>, String> {
        let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
            .map_err(|why| why.to_string())?
            .finish(settings::Flags::new(settings::builder()))
            .map_err(|why| why.to_string())?;
        let mut module = ObjectModule::new(
            ObjectBuilder::new(isa, "rable-private-scalar-bridge", default_libcall_names())
                .map_err(|why| why.to_string())?,
        );
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.returns.push(AbiParam::new(I64));
        let entry = module
            .declare_function("rable_main", Linkage::Export, &sig)
            .map_err(|why| why.to_string())?;
        let mut context = module.make_context();
        context.func =
            ir::Function::with_name_signature(ir::UserFuncName::user(0, entry.as_u32()), sig);
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut context.func, &mut fctx);
        let start = b.create_block();
        b.switch_to_block(start);
        let args = args
            .iter()
            .map(|&v| b.ins().iconst(I64, v as i64))
            .collect::<Vec<_>>();
        let (_, _, value) = companion.call(&mut module, &mut b, &args, ir::SourceLoc::default())?;
        b.ins().return_(&[value]);
        b.seal_all_blocks();
        b.finalize();
        context
            .verify(module.isa())
            .map_err(|why| why.to_string())?;
        module
            .define_function(entry, &mut context)
            .map_err(|why| why.to_string())?;
        let compiled = context
            .compiled_code()
            .ok_or("missing scalar bridge machine code")?;
        let [relocation] = compiled.buffer.relocs() else {
            return Err("scalar bridge requires exactly one actual call relocation".into());
        };
        let at = usize::try_from(
            relocation
                .offset
                .checked_sub(1)
                .ok_or("scalar bridge relocation lacks opcode")?,
        )
        .map_err(|_| "scalar bridge offset overflow")?;
        if relocation.kind != cranelift_codegen::binemit::Reloc::X86CallPCRel4
            || relocation.addend != -4
            || compiled.code_buffer().get(at..at + 5) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err("scalar bridge is not a direct PC-relative call".into());
        }
        let bytes = module.finish().emit().map_err(|why| why.to_string())?;
        buffer_link::validate_object(&bytes, &[SYMBOL].into(), &["rable_main"].into())?;
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes)
            .map_err(|why| why.to_string())?;
        let sites = file
            .sections()
            .flat_map(|section| section.relocations())
            .filter(|(_, relocation)| {
                matches!(relocation.target(), RelocationTarget::Symbol(id)
                    if file.symbol_by_index(id).is_ok_and(|s| s.name() == Ok(SYMBOL)))
            })
            .count();
        if sites != 1 {
            return Err("ordinary bridge must contain exactly one scalar call relocation".into());
        }
        Ok(bytes)
    }

    fn model_caller(companion: &ScalarCompanion<'_>, args: &[u64]) -> u64 {
        use std::{io::Read, os::unix::fs::PermissionsExt};
        let caller = caller(companion, args).unwrap();
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("model-only-ordinary-bridge");
        // Compiler-generated objects only, private temporary directory,
        // no publication or launch. Pure wrapper test has no runtime.
        link_parts_inner(&caller, None, None, Some(&companion.object), &path).unwrap();
        let mut original = fs::File::open(&path).unwrap();
        original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .unwrap();
        let mut bytes = Vec::new();
        original.read_to_end(&mut bytes).unwrap();
        // Validate that the exact independent helper symbol resolved into
        // the retained static image, then decode that image, not a relink.
        assert!(pure_byte_io::helper_entry(&bytes).is_ok());
        let model = rable_semantics::model_linux_elf(&bytes, 100_000).unwrap();
        assert_eq!(fs::read(&path).unwrap(), bytes);
        assert_eq!(
            original.metadata().unwrap().permissions().mode() & 0o7777,
            0o400
        );
        model.exit_arg
    }

    #[test]
    fn exact_verified_ordinary_companion_and_model_only_two_register_call() {
        let ordinary = parsed(SOURCE);
        let proof = rable_logic::verify(&ordinary).verified.unwrap();
        let companion = ScalarCompanion::prepare(&ordinary, &proof, 1).unwrap();
        assert_eq!(companion.function().name, "selected");
        assert_eq!(companion.abi.params, [Word::U8, Word::Bool]);
        assert_eq!(companion.abi.result, Word::U8);
        for (args, expected) in [([0, 0], 42), ([199, 1], 199), ([255, 1], 255)] {
            assert_eq!(companion.reference(&args).unwrap(), expected);
            assert_eq!(model_caller(&companion, &args), expected);
        }
        assert!(companion.reference(&[256, 1]).is_err());
        assert!(companion.reference(&[1, 2]).is_err());
        assert!(companion.reference(&[1]).is_err());
        assert!(caller(&companion, &[1]).is_err());
    }

    #[test]
    fn ordinary_companion_rejects_mismatched_mir_and_nonadmitted_targets() {
        let ordinary = parsed(SOURCE);
        let proof = rable_logic::verify(&ordinary).verified.unwrap();
        assert!(ScalarCompanion::prepare(&ordinary, &proof, 0).is_err());
        assert!(ScalarCompanion::prepare(&ordinary, &proof, 2).is_err());
        let changed = parsed(&SOURCE.replace("42", "43"));
        assert!(ScalarCompanion::prepare(&changed, &proof, 1).is_err());
        for source in [
            "#[total] #[verified] fn selected(x:i16)->i16 ensures{result==x} { return x; }",
            "#[total] #[verified] fn selected(x:u8)->u8 requires{x<3} ensures{result==x} {return x;}",
            "#[total] #[verified] fn selected(a:u8,b:u64,c:bool)->u8 ensures{result==a} {return a;}",
            "#[total] #[verified] fn main()->u8 ensures{result==1} {return 1;}",
        ] {
            let p = parsed(source);
            let proof = rable_logic::verify(&p).verified.unwrap();
            assert!(ScalarCompanion::prepare(&p, &proof, 0).is_err(), "{source}");
        }
    }

    #[test]
    fn canonical_companion_binds_exact_global_source_site_and_scalar_operands() {
        use rable_logic::canonical_pure::verify_canonical_pure;
        use rable_mir::canonical_program::lower_source;
        use rable_mir::resource_execution::lower_canonical;
        let graph = lower_source(MIXED_SOURCE).unwrap();
        let proof = verify_canonical_pure(&graph).unwrap();
        let plan = lower_canonical(&graph).unwrap();
        let bound = BoundCanonicalCompanion::prepare(&proof, &plan).unwrap();
        assert!(std::ptr::eq(bound.source, &graph));
        assert_eq!(bound.source.source(), MIXED_SOURCE);
        assert_eq!(bound.site.caller, 1);
        assert_eq!(bound.site.callee, 2);
        assert_eq!(bound.planned.site, bound.site);
        assert_eq!(bound.ordinary.index, 1);
        assert_eq!(bound.ordinary.function().name, "score");
        assert_eq!(bound.ordinary.abi.params, [Word::U64]);
        assert_eq!(bound.ordinary.abi.result, Word::U64);
        let body = graph.resource_function(1).unwrap();
        let rp::ResourceOp::Call {
            callee: 2,
            args,
            dest: rp::CallDest::Scalar(dest),
        } = &body.blocks[bound.site.block].ops[bound.site.operation]
        else {
            panic!("expected actual stored canonical scalar call")
        };
        assert_eq!(*dest, bound.destination);
        assert_eq!(args, &[rp::CallArg::Scalar(bound.arguments[0])]);
        assert!(matches!(
            bound.arguments.as_slice(),
            [rp::Operand::Local(_)]
        ));
        for (n, expected) in [(0, 0), (1, 73), (2, 0), (u64::MAX, 0)] {
            assert_eq!(bound.reference(&[n]).unwrap(), expected);
            // This exercises only the actual canonical ordinary closure and
            // the transport, with supplied test words; it is not an owner
            // history or proof of the resource entry that yields count.
            assert_eq!(model_caller(&bound.ordinary, &[n]), expected);
        }
        // A modified pure body requires a new ordinary proof even though the
        // global call identity and scalar ABI still agree.
        let changed = lower_source(&MIXED_SOURCE.replace("73", "74")).unwrap();
        let changed_plan = lower_canonical(&changed).unwrap();
        assert!(BoundCanonicalCompanion::prepare(&proof, &changed_plan).is_err());
        let duplicate_source = lower_source(MIXED_SOURCE).unwrap();
        let duplicate_plan = lower_canonical(&duplicate_source).unwrap();
        assert!(BoundCanonicalCompanion::prepare(&proof, &duplicate_plan).is_err());
        // Multiple stored cross-domain sites are outside this first bridge;
        // no guessing a preferred call and no fallback to another route.
        let duplicated = MIXED_SOURCE.replace(
            "let code:u64=score(count);",
            "let unused:u64=score(count); let code:u64=score(count);",
        );
        let graph = lower_source(&duplicated).unwrap();
        let proof = verify_canonical_pure(&graph).unwrap();
        let plan = lower_canonical(&graph).unwrap();
        assert!(BoundCanonicalCompanion::prepare(&proof, &plan).is_err());
    }

    // Transport-only witness for the two exact ordinary wrappers; the
    // actual nested resource caller/owner histories are a separate gate.
    fn nested_probe(
        companion: &BoundCanonicalCompanions<'_, '_>,
        planned: &PureCallPlan,
        word: u64,
    ) -> Result<u64, String> {
        let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
            .map_err(|why| why.to_string())?
            .finish(settings::Flags::new(settings::builder()))
            .map_err(|why| why.to_string())?;
        let mut module = ObjectModule::new(
            ObjectBuilder::new(
                isa,
                "rable-private-nested-scalar-transport",
                default_libcall_names(),
            )
            .map_err(|why| why.to_string())?,
        );
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.returns.push(AbiParam::new(I64));
        let id = module
            .declare_function("rable_main", Linkage::Export, &sig)
            .map_err(|why| why.to_string())?;
        let mut ctx = module.make_context();
        ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), sig);
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        let value = b.ins().iconst(I64, word as i64);
        let (_, _, result) = companion.call_for_plan(
            planned,
            &mut module,
            &mut b,
            &[value],
            ir::SourceLoc::default(),
        )?;
        b.ins().return_(&[result]);
        b.seal_all_blocks();
        b.finalize();
        ctx.verify(module.isa()).map_err(|why| why.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|why| why.to_string())?;
        let caller = module.finish().emit().map_err(|why| why.to_string())?;
        let symbol = nested_wrapper(planned.site.callee)?;
        buffer_link::validate_object(&caller, &[symbol.as_str()].into(), &["rable_main"].into())?;
        let private = tempfile::tempdir().map_err(|why| why.to_string())?;
        let image = private.path().join("model-only-nested-scalar-transport");
        link_parts_inner(&caller, None, None, Some(companion.object()), &image)?;
        use std::{io::Read, os::unix::fs::PermissionsExt};
        let mut original = fs::File::open(&image).map_err(|why| why.to_string())?;
        original
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let mut bytes = Vec::new();
        original
            .read_to_end(&mut bytes)
            .map_err(|why| why.to_string())?;
        let observed = rable_semantics::model_linux_elf(&bytes, 100_000)?;
        if fs::read(&image).map_err(|why| why.to_string())? != bytes {
            return Err("nested transport retained bytes changed".into());
        }
        Ok(observed.exit_arg)
    }

    #[test]
    fn nested_ordinary_union_exact_two_wrappers_three_source_sites_model_only() {
        use rable_logic::canonical_pure::verify_canonical_pure;
        use rable_mir::{canonical_program::lower_source, resource_execution::lower_canonical};
        let graph = lower_source(NESTED_SOURCE).unwrap();
        let proof = verify_canonical_pure(&graph).unwrap();
        let plan = lower_canonical(&graph).unwrap();
        let companion = BoundCanonicalCompanions::prepare(&proof, &plan).unwrap();
        assert_eq!(companion.roots.keys().copied().collect::<Vec<_>>(), [0, 2]);
        assert_eq!(companion.bindings.len(), 3);
        let file =
            ElfFile64::<cranelift_object::object::Endianness>::parse(companion.object()).unwrap();
        let globals = file
            .symbols()
            .filter(|s| s.is_global() && s.is_definition())
            .map(|s| s.name().unwrap())
            .collect::<BTreeSet<_>>();
        assert_eq!(
            globals,
            ["rable_entry_scalar_0", "rable_entry_scalar_2"].into()
        );
        let local = file
            .symbols()
            .filter(|s| {
                s.is_definition()
                    && !s.is_global()
                    && s.kind() == cranelift_object::object::SymbolKind::Text
            })
            .map(|s| s.name().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(local.len(), 2);
        assert_eq!(
            local.into_iter().collect::<BTreeSet<_>>(),
            ["rable_fn_0", "rable_fn_1"].into()
        );
        for binding in &companion.bindings {
            let (word, expected) = match binding.planned.site.callee {
                0 => (1, 73),
                2 => (0, 1),
                _ => panic!("unexpected stored ordinary root"),
            };
            assert_eq!(
                nested_probe(&companion, &binding.planned, word).unwrap(),
                expected
            );
        }
        // A structurally identical but distinct source/plan cannot borrow
        // the sealed ordinary proof authority.
        let distinct = lower_source(NESTED_SOURCE).unwrap();
        let wrong_plan = lower_canonical(&distinct).unwrap();
        assert!(BoundCanonicalCompanions::prepare(&proof, &wrong_plan).is_err());
        // A constructed same-type but different call site cannot select a
        // wrapper, even though its literal test argument is canonical.
        let mut wrong = companion.bindings[0].planned.clone();
        wrong.site.operation += 1;
        assert!(nested_probe(&companion, &wrong, 1).is_err());
    }
}

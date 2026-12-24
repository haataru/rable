//! Checked external scalar transport. The selected body keeps its private
//! one-word ABI and proof obligations. Only this wrapper is exported.
use cranelift_codegen::{
    ir::{self, InstBuilder, Value, condcodes::IntCC, types::I64},
    isa,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module};
use cranelift_object::ObjectModule;
use rable_mir::{Function, Ty};

/// Returns the compiled wrapper frame size for inclusion in the existing
/// conservative native call-chain resource bound.
pub(super) fn emit(
    module: &mut ObjectModule,
    body: FuncId,
    selected: &Function,
    symbol: &str,
) -> Result<usize, String> {
    if selected.params.len() > 8
        || !matches!(selected.ret, Ty::Unit | Ty::Bool) && !selected.ret.is_integer()
    {
        return Err("unsupported native scalar entry signature".into());
    }
    let types = selected
        .params
        .iter()
        .map(|n| {
            let local = selected
                .locals
                .get(*n)
                .ok_or("invalid native scalar entry parameter")?;
            if local.mutable || !(local.ty.is_integer() || local.ty == Ty::Bool) {
                return Err("unsupported native scalar entry parameter type or mutability");
            }
            Ok(&local.ty)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.params
        .extend(types.iter().map(|_| ir::AbiParam::new(I64)));
    // Two *normal* integer results, no StructReturn or implicit pointer.
    sig.returns
        .extend([ir::AbiParam::new(I64), ir::AbiParam::new(I64)]);
    let id = module
        .declare_function(symbol, Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    let mut ctx = module.make_context();
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), sig);
    let callee = module.declare_func_in_func(body, &mut ctx.func);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let start = b.create_block();
    let invalid = b.create_block();
    b.append_block_params_for_function_params(start);
    b.switch_to_block(start);
    let args = b.block_params(start).to_vec();
    for (ty, word) in types.into_iter().zip(&args) {
        if let Some(ok) = canonical(&mut b, ty, *word)? {
            let next = b.create_block();
            b.ins().brif(ok, next, &[], invalid, &[]);
            b.switch_to_block(next);
        }
    }
    // This is the only call edge to the selected body from the wrapper.
    // Every raw word has been checked before this point. Keep exact bits,
    // with no silent truncation, conversion or user-supplied pointer.
    let call = b.ins().call(callee, &args);
    let result = *b
        .inst_results(call)
        .first()
        .ok_or("missing native scalar entry result")?;
    let value = if selected.ret == Ty::Unit {
        b.ins().iconst(I64, 0)
    } else {
        result
    };
    let status = b.ins().iconst(I64, 0);
    b.ins().return_(&[status, value]);
    b.switch_to_block(invalid);
    let status = b.ins().iconst(I64, 1);
    let value = b.ins().iconst(I64, 0);
    b.ins().return_(&[status, value]);
    b.seal_all_blocks();
    b.finalize();
    ctx.verify(module.isa())
        .map_err(|e| format!("invalid scalar entry wrapper IR: {e}"))?;
    module
        .define_function(id, &mut ctx)
        .map_err(|e| format!("compiling scalar entry wrapper: {e}"))?;
    Ok(ctx
        .compiled_code()
        .ok_or("missing scalar entry wrapper machine code")?
        .frame_size as usize)
}

/// The source scalar types have exact canonical 64-bit representations.
/// Mathematical range checks on signed/unsigned words are equivalent to
/// testing sign-/zero-extension, without narrowing or changing the word.
fn canonical(b: &mut FunctionBuilder<'_>, ty: &Ty, word: Value) -> Result<Option<Value>, String> {
    if *ty == Ty::Bool {
        return Ok(Some(b.ins().icmp_imm(
            IntCC::UnsignedLessThanOrEqual,
            word,
            1,
        )));
    }
    if matches!(ty, Ty::I64 | Ty::U64) {
        return Ok(None);
    }
    let (lo, hi) = ty
        .integer_bounds()
        .ok_or("unsupported external scalar representation")?;
    let hi = i64::try_from(hi).map_err(|_| "invalid narrow scalar bound")?;
    if lo < 0 {
        let lo = i64::try_from(lo).map_err(|_| "invalid narrow scalar bound")?;
        let lower = b.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, word, lo);
        let upper = b.ins().icmp_imm(IntCC::SignedLessThanOrEqual, word, hi);
        Ok(Some(b.ins().band(lower, upper)))
    } else {
        Ok(Some(b.ins().icmp_imm(
            IntCC::UnsignedLessThanOrEqual,
            word,
            hi,
        )))
    }
}

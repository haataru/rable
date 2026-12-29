//! Original bounded stream transition adapter for the shared conditional
//! Copy-body planner. No ordinary token or synthetic Fold proof. Exact
//! original Stream root/body identity and line/state/result scope survive
//! through the same full-value, must-initialization and ranked CFG machinery.
//! No machine companion, object, ELF or public admission.
use super::{
    fold::{self, BodyScope, CallView, FoldBody},
    *,
};
use crate::o0::{copy_call_abi::stream::StreamCallAbi, stream_callback_plan as sc};
use rable_logic::VerifiedStreamTransition;

struct Scope<'a, 'p> {
    plan: &'a sc::Plan<'p>,
}
impl<'p> BodyScope<'p> for Scope<'_, 'p> {
    type Identity = sc::Identity;
    fn frame(&self, id: usize) -> R<(Self::Identity, &'p Function)> {
        let f = self
            .plan
            .frames
            .get(&id)
            .ok_or_else(|| error("stream scoped original body absent"))?;
        if f.identity.source != id
            || self
                .plan
                .caller
                .abi
                .program()
                .functions
                .get(id)
                .is_none_or(|src| !std::ptr::eq(src, f.source))
            || f.source.blocks.len() != f.blocks.len()
            || !f.source.verified
            || !f.source.total
        {
            return Err(error("stream scoped original body identity differs"));
        }
        Ok((f.identity, f.source))
    }
    fn checked(&self, f: &Function, id: u32) -> bool {
        self.plan.frames.values().any(|b| std::ptr::eq(b.source, f))
            && self.plan.caller.abi.check_proved(&f.name, id)
    }
    fn dead(&self, f: &Function, b: usize) -> bool {
        self.plan.frames.values().any(|v| std::ptr::eq(v.source, f))
            && self.plan.caller.abi.block_unreachable(&f.name, b)
    }
    fn contract_scratch(&self, id: usize) -> R<usize> {
        fn need(p: &sc::Predicate) -> usize {
            match p {
                sc::Predicate::Compare { lhs, rhs, .. } => 1.max(need(lhs)).max(1 + need(rhs)),
                sc::Predicate::And(a, b) | sc::Predicate::Or(a, b) => need(a).max(need(b)),
                sc::Predicate::Not(a) => need(a),
                _ => 0,
            }
        }
        let f = self
            .plan
            .frames
            .get(&id)
            .ok_or_else(|| error("stream scoped original body absent"))?;
        if f.guards.len() != f.source.requires.len()
            || f.guards
                .iter()
                .zip(&f.source.requires)
                .any(|(g, e)| !std::ptr::eq(g.source, e))
        {
            return Err(error("stream scoped original requires identity differs"));
        }
        f.guards
            .iter()
            .map(|g| {
                g.predicate.as_ref().map(need).ok_or_else(|| {
                    error("stream scoped requires outside exact supported predicate")
                })
            })
            .try_fold(0, |n, v| v.map(|v| n.max(v)))
    }
    fn call_count(&self) -> usize {
        self.plan.calls.len()
    }
    fn call(&self, ordinal: usize) -> R<CallView<'p, Self::Identity>> {
        let c = self
            .plan
            .calls
            .get(ordinal)
            .ok_or_else(|| error("stream scoped original call ordinal absent"))?;
        let (caller, source) = self.frame(c.caller.source)?;
        let (callee, target) = self.frame(c.callee.source)?;
        if caller != c.caller
            || callee != c.callee
            || source
                .blocks
                .get(c.block)
                .and_then(|b| b.statements.get(c.statement))
                .is_none_or(|s| !std::ptr::eq(s, c.source))
            || !std::ptr::eq(c.requires, target.requires.as_slice())
        {
            return Err(error("stream scoped original call detached"));
        }
        Ok(CallView {
            caller,
            caller_id: c.caller.source,
            callee,
            target,
            block: c.block,
            statement: c.statement,
            live: c.live,
            destination: c.destination,
            arguments: c.arguments,
            requires: c.requires,
        })
    }
    fn rank(&self, id: usize, block: usize) -> R<(&'p Expr, &'p [Expr])> {
        let (_, source) = self.frame(id)?;
        let cut = self.plan.frames[&id]
            .blocks
            .get(block)
            .ok_or_else(|| error("stream scoped rank block absent"))?;
        let original = source
            .blocks
            .get(block)
            .ok_or_else(|| error("stream scoped original rank absent"))?;
        if cut.id != block || !std::ptr::eq(cut.source, original) {
            return Err(error("stream scoped rank source differs"));
        }
        Ok((
            original
                .decreases
                .as_ref()
                .ok_or_else(|| error("stream scoped original decreases absent"))?,
            &original.invariants,
        ))
    }
}
#[derive(Debug)]
pub(in super::super::super) struct Plan<'p> {
    pub(in super::super::super) original: sc::Plan<'p>,
    pub(in super::super::super) bodies: BTreeMap<usize, FoldBody<'p, sc::Identity>>,
    pub(in super::super::super) abi: StreamCallAbi<'p>,
}
#[cfg(test)]
impl Plan<'_> {
    pub(in super::super::super) fn require_own_companion(&self) -> R<()> {
        self.original.require_own_companion()
    }
}
pub(in super::super::super) fn prepare(proof: &VerifiedStreamTransition) -> R<Plan<'_>> {
    let original = sc::prepare(proof)?;
    let scope = Scope { plan: &original };
    let mut bodies = BTreeMap::new();
    let mut scratch = BTreeMap::new();
    for &id in original.frames.keys() {
        let b = fold::body(&scope, id)?;
        scratch.insert(
            id,
            b.stage_words
                .checked_add(b.scalar_words)
                .ok_or_else(|| error("stream scoped body stage/scratch extent"))?,
        );
        bodies.insert(id, b);
    }
    let abi = StreamCallAbi::build(&original, &scratch)?;
    for (&id, b) in &bodies {
        let frame = &abi.frames[&id];
        let f = &original.frames[&id];
        if b.identity != f.identity
            || !std::ptr::eq(b.source, frame.source())
            || !std::ptr::eq(b.source, f.source)
            || b.blocks.len() != b.source.blocks.len()
            || b.initialized.len() != b.blocks.len()
        {
            return Err(error(
                "stream scoped shared body/original frame identity differs",
            ));
        }
        for i in 0..b.source.locals.len() {
            let l = b.locals.local(i)?;
            let bank = frame.local_bank(i)?;
            if l.first_word() != bank.first()
                || l.shape().word_count() != bank.count()
                || l.shape().ty() != frame.local_shape(i)?.ty()
                || l.shape().lanes() != frame.local_shape(i)?.lanes()
            {
                return Err(error("stream scoped exact logical/physical frame differs"));
            }
        }
        for i in 0..scratch[&id] {
            if frame.scratch(i)?.displacement() != -8 * ((b.locals.words() + i + 1) as i32) {
                return Err(error("stream scoped stage/scratch physical role differs"));
            }
        }
    }
    if abi.sites.len() != original.calls.len() || abi.packets.len() != original.calls.len() {
        return Err(error(
            "stream scoped exact whole call site catalogue differs",
        ));
    }
    Ok(Plan {
        original,
        bodies,
        abi,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn rank()->u8 ensures{result==0}{let mut i:u8=2;while i>0 invariant{i<=2} decreases{i}{i=i-1;}return i;}
#[verified] #[total] fn tick(a:u8)->u8 requires{a<32} ensures{result==a+1}{return a+1;}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=tick(count);}
    let a:[u8;2]=[rank(),0];
    return new Step{next:new State{count,tag:s.tag,small:s.small,medium:s.medium,wide:s.wide,mark:s.mark,top:s.top,flag:!s.flag},report:new Report{lo,hi,used},status:a[0],stop:kind==0&&used==1&&lo==88};
}
"#;
    #[test]
    fn exact_original_stream_shared_body_scope_state_array_and_rank() {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        let proof =
            verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
                .unwrap();
        let p = prepare(&proof).unwrap();
        assert!(p.require_own_companion().is_err());
        assert_eq!(p.bodies.len(), p.original.frames.len());
        assert_eq!(p.abi.roots[1].wire_words, 13);
        assert!(p.abi.chain_bytes <= 32768);
        assert!(
            p.bodies
                .values()
                .any(|b| b.ranks.iter().any(|r| !r.backedges.is_empty()))
        );
        assert!(p.bodies.values().any(|b| {
            b.source
                .locals
                .iter()
                .any(|l| matches!(l.ty, Ty::Array(..)))
        }));
        for (&id, b) in &p.bodies {
            assert!(std::ptr::eq(b.source, &proof.projection().functions[id]));
            assert_eq!(b.identity, p.original.frames[&id].identity);
            for rank in &b.ranks {
                let orig = &b.source.blocks[rank.block];
                assert!(std::ptr::eq(
                    rank.decreases,
                    orig.decreases.as_ref().unwrap()
                ));
                assert!(std::ptr::eq(rank.invariants, orig.invariants.as_slice()));
            }
            for (bid, block) in b.blocks.iter().enumerate() {
                if p.original.caller.abi.block_unreachable(&b.source.name, bid) {
                    assert!(block.steps.is_empty());
                    assert!(matches!(block.tail, fold::FoldTail::Trap));
                    continue;
                }
                assert_eq!(block.steps.len(), b.source.blocks[bid].statements.len());
                for step in &block.steps {
                    if let fold::FoldStep::Call {
                        ordinal, callee, ..
                    } = step
                    {
                        assert_eq!(*callee, p.original.calls[*ordinal].callee);
                        assert_eq!(p.abi.sites[*ordinal].callee, callee.source);
                        assert!(std::ptr::eq(
                            p.abi.packets[*ordinal].callee,
                            p.bodies[&callee.source].source
                        ));
                    }
                }
            }
        }
        let wrapper = &p.bodies[&p.original.roots[1].source];
        assert!(wrapper.blocks.iter().flat_map(|b|&b.steps).any(|s|matches!(s,fold::FoldStep::Call{callee,..} if callee.source==p.abi.sites.iter().find(|c|c.caller==wrapper.identity.source).unwrap().callee)));
        assert!(
            p.abi
                .packets
                .iter()
                .any(|p| p.wire_words == 13 && p.stack_install.len() == 7)
        );
    }
}

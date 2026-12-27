//! Evidence-only description of a prospective compiler-owned bounded
//! snapshot and three ordinary local call roles. The emitted frame,
//! actual byte copy, cleanup, control flow and decoded comparison are
//! intentionally absent here. This type grants no native admission.
use super::VerifiedFileFold;
use crate::Verdict;
use rable_mir::{
    BlockId, CheckId, Function, Program, Statement, Ty,
    file_validator::FileValidatorPlan,
    pure_file_fold::{FileFoldEntries, MAX_CHUNK_BYTES},
};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_FOLD_EXPLICIT_SLOT_BYTES: u32 = 4096 + 2 * 8 * 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FileFoldRootIndices {
    pub init: usize,
    pub step: usize,
    pub finish: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FileFoldScratch {
    /// Actual logical snapshot capacity. No inactive byte is authorized.
    pub snapshot_bytes: u32,
    /// Aligned reservation, including inactive alignment padding.
    pub snapshot_storage_bytes: u32,
    pub committed_offset: u32,
    pub proposal_offset: u32,
    pub state_words: usize,
    pub slot_bytes: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FileFoldBounds {
    pub max_file_reads: u64,
    pub max_snapshot_reads: u64,
    pub max_chunks: u64,
    pub max_helper_calls: u64,
    pub max_positive_allocations: u8,
}

#[derive(Debug)]
pub struct PrivateFileFoldAbi<'a> {
    proof: &'a VerifiedFileFold,
    entries: FileFoldEntries<'a>,
    roots: FileFoldRootIndices,
    reachable: BTreeSet<&'a str>,
    state_fields: &'a [(String, Ty)],
    scratch: FileFoldScratch,
    bounds: FileFoldBounds,
}

impl<'a> PrivateFileFoldAbi<'a> {
    pub fn program(&self) -> &'a Program {
        self.proof.projection()
    }

    pub fn acquisition(&self) -> &'a FileValidatorPlan {
        self.proof.acquisition().plan()
    }

    pub fn entries(&self) -> FileFoldEntries<'a> {
        self.entries
    }

    /// Exact pre-emission indices; the prospective backend still needs to
    /// bind the reordered local function identities to actual object code.
    pub fn roots(&self) -> FileFoldRootIndices {
        self.roots
    }

    pub fn state_fields(&self) -> &'a [(String, Ty)] {
        self.state_fields
    }

    pub fn scratch(&self) -> FileFoldScratch {
        self.scratch
    }

    pub fn bounds(&self) -> FileFoldBounds {
        self.bounds
    }

    /// One compiler-owned hidden aggregate result slot, no source parameter.
    pub fn init_argument_words(&self) -> usize {
        1
    }

    /// Hidden result slot + exact declaration-order state + lo, hi, used.
    pub fn step_argument_words(&self) -> usize {
        1 + self.scratch.state_words + 3
    }

    /// Init and Step both return the same nominal flat state into their
    /// respective compiler-owned slot; the ordinary return sentinel is 0.
    pub fn state_result_words(&self) -> usize {
        self.scratch.state_words
    }

    /// Finish takes only the state words and returns one ordinary u8 word,
    /// with its separately proved application range 0..127.
    pub fn finish_argument_words(&self) -> usize {
        self.scratch.state_words
    }

    pub fn finish_result_words(&self) -> usize {
        1
    }

    /// Only actual reachable ordinary source/generated functions have local
    /// check evidence. This view never returns the ordinary proof token.
    pub fn reachable_function(&self, function: &str) -> bool {
        self.reachable.contains(function)
    }

    pub fn check_proved(&self, function: &str, check: CheckId) -> bool {
        self.reachable_function(function) && self.proof.ordinary.check_proved(function, check)
    }

    pub fn block_unreachable(&self, function: &str, block: BlockId) -> bool {
        self.reachable_function(function) && self.proof.ordinary.block_unreachable(function, block)
    }
}

impl VerifiedFileFold {
    /// Reconstruct and rebind exact source, acquisition and ordinary proof
    /// before exposing prospective private ABI metadata. No actual stack slot,
    /// host pointer, memory read, external symbol selector or code token.
    pub fn private_abi(&self) -> Result<PrivateFileFoldAbi<'_>, String> {
        let entries = self.checked_entries()?;
        let graph = self.projection();
        let Ty::Record {
            fields: state_fields,
            ..
        } = entries.state_ty
        else {
            return Err("file fold ABI requires a nominal scalar state".into());
        };
        let n = state_fields.len();
        if !(1..=8).contains(&n)
            || state_fields
                .iter()
                .any(|(_, ty)| !ty.is_integer() && *ty != Ty::Bool)
            || entries.init.ret != *entries.state_ty
            || entries.step.ret != *entries.state_ty
            || entries.finish.ret != Ty::U8
        {
            return Err("file fold ABI state and result types differ".into());
        }
        let layout = entries
            .state_ty
            .record_layout()
            .ok_or("file fold ABI invalid record layout")?;
        if layout.words != n
            || layout.fields.len() != n
            || layout
                .fields
                .iter()
                .enumerate()
                .any(|(i, f)| f.offset != i || f.words != 1)
        {
            return Err("file fold ABI requires exact flat word order".into());
        }
        let names = graph
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        if names.len() != graph.functions.len() {
            return Err("duplicate file fold ABI function identity".into());
        }
        let index = |entry: &Function| {
            let i = *names
                .get(entry.name.as_str())
                .ok_or("missing fold ABI entry")?;
            if graph.functions.get(i) != Some(entry) {
                return Err("file fold ABI entry differs from its proved function");
            }
            Ok(i)
        };
        let roots = FileFoldRootIndices {
            init: index(entries.init)?,
            step: index(entries.step)?,
            finish: index(entries.finish)?,
        };
        let original_step = index(entries.original_step)?;
        let original_finish = index(entries.original_finish)?;
        if [
            roots.init,
            roots.step,
            roots.finish,
            original_step,
            original_finish,
        ]
        .into_iter()
        .collect::<BTreeSet<_>>()
        .len()
            != 5
        {
            return Err("file fold ABI role identities overlap".into());
        }
        for (wrapper, original) in [
            (entries.step, entries.original_step),
            (entries.finish, entries.original_finish),
        ] {
            let calls = wrapper
                .blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter_map(|stmt| match stmt {
                    Statement::Call { function, .. } => Some(function.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if calls != [original.name.as_str()] {
                return Err("file fold ABI wrapper does not call exact original once".into());
            }
        }
        let mut reachable = BTreeSet::new();
        let mut pending = vec![roots.init, roots.step, roots.finish];
        while let Some(i) = pending.pop() {
            let f = graph
                .functions
                .get(i)
                .ok_or("missing file fold ABI callee")?;
            if !reachable.insert(f.name.as_str()) {
                continue;
            }
            if !f.verified || !f.total {
                return Err("file fold ABI reaches unverified or non-total callee".into());
            }
            for stmt in f.blocks.iter().flat_map(|b| &b.statements) {
                if let Statement::Call { function, .. } = stmt {
                    pending.push(
                        *names
                            .get(function.as_str())
                            .ok_or("unknown file fold ABI callee")?,
                    );
                }
            }
        }
        if !reachable.contains(entries.original_step.name.as_str())
            || !reachable.contains(entries.original_finish.name.as_str())
            || self.findings().iter().any(|f| f.verdict != Verdict::Proved)
        {
            return Err("file fold ABI lacks complete exact closure evidence".into());
        }
        let limit = self.acquisition().plan().limit;
        let snapshot_bytes = u32::try_from(limit).map_err(|_| "file fold snapshot bound")?;
        let snapshot_storage_bytes = snapshot_bytes
            .checked_add(7)
            .map(|n| n & !7)
            .ok_or("file fold snapshot alignment overflow")?;
        let state_bytes = (n as u32)
            .checked_mul(8)
            .ok_or("file fold state size overflow")?;
        let proposal_offset = snapshot_storage_bytes
            .checked_add(state_bytes)
            .ok_or("file fold proposal offset overflow")?;
        let slot_bytes = proposal_offset
            .checked_add(state_bytes)
            .filter(|&v| v <= MAX_FOLD_EXPLICIT_SLOT_BYTES)
            .ok_or("file fold explicit slot exceeds bound")?;
        let max_chunks = limit.div_ceil(MAX_CHUNK_BYTES);
        let max_helper_calls = max_chunks.checked_add(2).ok_or("file fold call bound")?;
        let max_file_reads = self.acquisition().max_read_requests();
        if max_chunks > 256 || max_file_reads != limit + 1 {
            return Err("file fold ABI read/iteration bounds differ".into());
        }
        let scratch = FileFoldScratch {
            snapshot_bytes,
            snapshot_storage_bytes,
            committed_offset: snapshot_storage_bytes,
            proposal_offset,
            state_words: n,
            slot_bytes,
        };
        let bounds = FileFoldBounds {
            max_file_reads,
            max_snapshot_reads: limit,
            max_chunks,
            max_helper_calls,
            max_positive_allocations: if limit == 0 { 2 } else { 3 },
        };
        Ok(PrivateFileFoldAbi {
            proof: self,
            entries,
            roots,
            reachable,
            state_fields,
            scratch,
            bounds,
        })
    }
}

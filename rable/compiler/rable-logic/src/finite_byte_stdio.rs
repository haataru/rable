//! Diagnostic composition of existing, separately verified ordinary and
//! bounded byte-I/O models. No new proof or native admission is created.

use crate::{
    FiniteByteImageError, ObservationMismatch, ProofNormalObservation, ProofReadOutcome,
    ProofValue, ProofWriteObservation, VerifiedByteBuffer, VerifiedProgram,
    check_finite_byte_image,
};
use rable_mir::byte_buffer::{BufferFunction, Exit, LocalType, Op};
use rable_semantics::byte_buffer_cfg::{Rejected, explore_closed};
use std::collections::BTreeSet;

const REFERENCE_FUEL: usize = 65_536;
const EXPECTED_PATHS: usize = 2 * 256 + 2;

#[derive(Clone, Debug)]
pub enum FiniteByteStdioError {
    UnsupportedEffectProfile,
    WriteBeforeRead,
    Image(FiniteByteImageError),
    ReferenceRejected(Rejected),
    ReferenceMismatch(ObservationMismatch),
    ObservationMismatch {
        missing: Option<ProofNormalObservation>,
        unexpected: Option<ProofNormalObservation>,
    },
    PathCount {
        observed: usize,
        expected: usize,
    },
}

// The bounded observation records at most one read and one write but has no
// timestamp. Establish read-before-write separately on all syntactically
// reachable CFG paths, even when some scalar branches are impossible.
fn check_profile(f: &BufferFunction) -> Result<(), FiniteByteStdioError> {
    use FiniteByteStdioError::*;
    if !f.params.is_empty()
        || f.return_type != Some(LocalType::U8)
        || f.locals
            .iter()
            .any(|local| !matches!(local, LocalType::U8 | LocalType::U64 | LocalType::Bool))
    {
        return Err(UnsupportedEffectProfile);
    }
    let mut reads = 0;
    let mut writes = 0;
    for block in &f.blocks {
        for op in &block.ops {
            match op {
                Op::Assign { .. } | Op::Eq { .. } => (),
                Op::ReadStdinByte { .. } => reads += 1,
                Op::WriteStdoutByte { .. } => writes += 1,
                _ => return Err(UnsupportedEffectProfile),
            }
        }
        if !matches!(
            block.exit,
            Exit::Goto(_) | Exit::Branch { .. } | Exit::Return(_)
        ) {
            return Err(UnsupportedEffectProfile);
        }
    }
    if reads != 1 || writes != 1 {
        return Err(UnsupportedEffectProfile);
    }

    // Only the private, already admitted CFG calls this function. Its block
    // IDs and acyclicity have been checked. The visited pair bounds this
    // check to at most twice the number of blocks, regardless of path count.
    let mut pending = vec![(f.entry, false)];
    let mut visited = BTreeSet::new();
    while let Some((id, mut read)) = pending.pop() {
        if !visited.insert((id, read)) {
            continue;
        }
        let block = &f.blocks[id];
        for op in &block.ops {
            match op {
                Op::ReadStdinByte { .. } => read = true,
                Op::WriteStdoutByte { .. } if !read => return Err(WriteBeforeRead),
                _ => (),
            }
        }
        match block.exit {
            Exit::Goto(next) => pending.push((next, read)),
            Exit::Branch {
                then_block,
                else_block,
                ..
            } => {
                pending.push((then_block, read));
                pending.push((else_block, read));
            }
            Exit::Return(_) => (),
            _ => return Err(UnsupportedEffectProfile),
        }
    }
    Ok(())
}

// Independently construct the mathematical observation relation for a
// completed one-byte read followed by a conditional one-byte write. The
// four codes follow the existing stdio-byte example.
fn expected(image: &[u8; 256]) -> BTreeSet<ProofNormalObservation> {
    let mut result = BTreeSet::new();
    for input in u8::MIN..=u8::MAX {
        let byte = image[usize::from(input)];
        for success in [true, false] {
            result.insert(ProofNormalObservation {
                read: Some(ProofReadOutcome::Byte(input)),
                write: Some(ProofWriteObservation { byte, success }),
                return_value: ProofValue::U8(if success { 0 } else { 3 }),
            });
        }
    }
    for (outcome, code) in [(ProofReadOutcome::Eof, 1), (ProofReadOutcome::Error, 2)] {
        result.insert(ProofNormalObservation {
            read: Some(outcome),
            write: None,
            return_value: ProofValue::U8(code),
        });
    }
    result
}

fn check_with_fuel(
    pure: &VerifiedProgram,
    helper: &str,
    effect: &VerifiedByteBuffer,
    fuel: usize,
) -> Result<(), FiniteByteStdioError> {
    use FiniteByteStdioError::*;
    check_profile(effect.function())?;

    // Explore the exact CFG bound to its token, not another function or a
    // caller-supplied Exploration. Reject incomplete searches and disagreement.
    let reference = explore_closed(effect.function(), fuel).map_err(ReferenceRejected)?;
    effect
        .check_reference_observations(&reference)
        .map_err(ReferenceMismatch)?;

    // Recompute and prove the exact candidate from the immutable ordinary
    // function graph. A table inferred only by execution cannot pass.
    let image = check_finite_byte_image(pure, helper).map_err(Image)?;
    let required = expected(&image);
    let observed: BTreeSet<_> = effect
        .observed_normal_observations()
        .iter()
        .copied()
        .collect();
    let missing = required.difference(&observed).next().copied();
    let unexpected = observed.difference(&required).next().copied();
    if missing.is_some() || unexpected.is_some() {
        return Err(ObservationMismatch {
            missing,
            unexpected,
        });
    }
    if effect.normal_paths() != EXPECTED_PATHS {
        return Err(PathCount {
            observed: effect.normal_paths(),
            expected: EXPECTED_PATHS,
        });
    }
    Ok(())
}

/// Check that a separately admitted, closed scalar byte-I/O CFG implements
/// the exact image of an ordinary verified total byte function under the
/// existing bounded, modeled observations. For data input, it must attempt
/// one write of the mapped byte and return 0/3 for success/failure; for
/// EOF/read error it must not write and must return 1/2 respectively.
///
/// The interpreter proposes the pure image and ordinary verification proves
/// it for every input. An independent reference exploration of the exact
/// effect CFG must agree with the effect token within 65,536 node visits.
/// All 514 correlated observations and the normal path count must match.
/// The read must precede the write on every structurally reachable path.
///
/// This diagnostic does not establish a native or effectful helper call,
/// machine-code refinement, wall-clock totality, or any new admission.
pub fn check_finite_byte_stdio(
    pure: &VerifiedProgram,
    helper: &str,
    effect: &VerifiedByteBuffer,
) -> Result<(), FiniteByteStdioError> {
    check_with_fuel(pure, helper, effect, REFERENCE_FUEL)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{verify, verify_byte_buffer};

    #[test]
    fn incomplete_reference_does_not_substitute_partial_observations() {
        let pure = rable_mir::lower(
            &rable_syntax::parse(
                "#[verified] #[total] fn echo(x:u8)->u8 ensures{result==x}{return x;}",
            )
            .unwrap(),
        )
        .unwrap();
        let pure = verify(&pure).verified.unwrap();
        let ast =
            rable_syntax::parse(include_str!("../../../examples/stdio-byte/main.rb")).unwrap();
        let (f, allowed) = rable_mir::byte_buffer::lower_source(&ast).unwrap();
        let effect = verify_byte_buffer(&f, &allowed).unwrap();
        assert!(matches!(
            check_with_fuel(&pure, "echo", &effect, 0),
            Err(FiniteByteStdioError::ReferenceMismatch(
                ObservationMismatch::Incomplete
            ))
        ));
    }
}

//! Independent finite observation of caller path selection and acquisition.
//! All responses are synthetic schedule values, and no files are opened.
//! The selector is intentionally not called here: reconstruct the decision
//! from the raw active prefix and declared names.
use crate::file_validator_reference::{self, Report, Schedule};
use rable_mir::declared_read_paths::{DeclaredReadPaths, PathError, PathInput};
use rable_mir::file_validator::{FileValidatorError, FileValidatorPlan, MAX_PATH_BYTES};

#[derive(Clone, Copy, Debug)]
pub struct NamedSchedule<'a> {
    pub name: &'a [u8],
    pub responses: Schedule<'a>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReferenceObservation {
    Rejected(PathError),
    Selected {
        index: usize,
        name: Vec<u8>,
        acquisition: Box<Report>,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReferenceError {
    ScheduleBinding,
    Plan(FileValidatorError),
    Acquisition(file_validator_reference::Rejected),
}

pub fn observe(
    declaration: &DeclaredReadPaths,
    input: &PathInput,
    schedules: &[NamedSchedule<'_>],
    fuel: u64,
) -> Result<ReferenceObservation, ReferenceError> {
    // Check boundedness before slicing; only active bytes enter grammar.
    if input.used == 0 || input.used > MAX_PATH_BYTES as u64 {
        return Ok(ReferenceObservation::Rejected(PathError::Invalid));
    }
    let mut name = Vec::new();
    for &byte in input.bytes.iter().take(input.used as usize) {
        if !matches!(byte,b'0'..=b'9'|b'A'..=b'Z'|b'a'..=b'z'|b'.'|b'_'|b'-') {
            return Ok(ReferenceObservation::Rejected(PathError::Invalid));
        }
        name.push(byte);
    }
    if name == [b'.'] || name == [b'.', b'.'] {
        return Ok(ReferenceObservation::Rejected(PathError::Invalid));
    }
    let mut found = None;
    for (index, entry) in declaration.names().iter().enumerate() {
        if entry.len() == name.len() && entry.iter().zip(&name).all(|(a, b)| a == b) {
            found = Some(index);
            break;
        }
    }
    let Some(index) = found else {
        return Ok(ReferenceObservation::Rejected(PathError::Undeclared));
    };
    // Bind every schedule by exact logical identity; order and cardinality
    // are part of the private finite catalog. Never consume a peer reply.
    if schedules.len() != declaration.names().len()
        || !schedules
            .iter()
            .zip(declaration.names())
            .all(|(s, n)| s.name == n.as_slice())
    {
        return Err(ReferenceError::ScheduleBinding);
    }
    let plan = FileValidatorPlan::canonical(&name, declaration.file_limit())
        .map_err(ReferenceError::Plan)?;
    let acquisition = file_validator_reference::run_checked_file_validator(
        &plan,
        schedules[index].responses,
        fuel,
    )
    .map_err(ReferenceError::Acquisition)?;
    Ok(ReferenceObservation::Selected {
        index,
        name,
        acquisition: Box::new(acquisition),
    })
}

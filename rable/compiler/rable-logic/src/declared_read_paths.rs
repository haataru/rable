//! Per-declaration literal acquisition proof binding. New private modeled
//! selection boundary only; no native authority or effectful caller lowering.
//! Every branch uses the existing checked canonical file validator.
use crate::{FileValidatorProofError, VerifiedFileValidator, verify_file_validator};
use rable_mir::declared_read_paths::{DeclaredReadPaths, PathError, PathInput, ReadPathId};
use rable_mir::file_validator::{Effect, FileValidatorError, FileValidatorPlan};
use rable_semantics::declared_read_path_reference::{
    self, NamedSchedule, ReferenceError, ReferenceObservation,
};

#[derive(Clone, Debug)]
pub struct VerifiedDeclaredReadPaths {
    declaration: DeclaredReadPaths,
    branches: Vec<VerifiedFileValidator>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BindError {
    Plan(FileValidatorError),
    Proof(FileValidatorProofError),
    Identity,
    Reference(ReferenceError),
}
impl VerifiedDeclaredReadPaths {
    pub fn verify(declaration: &DeclaredReadPaths) -> Result<Self, BindError> {
        let mut branches = Vec::with_capacity(declaration.names().len());
        for name in declaration.names() {
            let plan = FileValidatorPlan::canonical(name, declaration.file_limit())
                .map_err(BindError::Plan)?;
            let proof = verify_file_validator(&plan).map_err(BindError::Proof)?;
            if proof.plan() != &plan
                || plan.path != *name
                || plan.effects != [Effect::Alloc, Effect::Io]
                || proof.max_read_requests() != plan.limit + 1
            {
                return Err(BindError::Identity);
            }
            branches.push(proof);
        }
        Ok(Self {
            declaration: declaration.clone(),
            branches,
        })
    }
    pub fn declaration(&self) -> &DeclaredReadPaths {
        &self.declaration
    }
    pub fn select(&self, input: &PathInput) -> Result<ReadPathId<'_>, PathError> {
        self.declaration.select(input)
    }
    pub fn branch(&self, selected: ReadPathId<'_>) -> Result<&VerifiedFileValidator, BindError> {
        let index = self
            .declaration
            .index(selected)
            .ok_or(BindError::Identity)?;
        let actual = self.branches.get(index).ok_or(BindError::Identity)?;
        let path = self
            .declaration
            .resolve(selected)
            .ok_or(BindError::Identity)?;
        if actual.plan().path != path || actual.plan().limit != self.declaration.file_limit() {
            return Err(BindError::Identity);
        }
        Ok(actual)
    }
    /// Compare the typed selection and independently derived modeled branch;
    /// rejected inputs produce no acquisition report, even when supplied
    /// an unusable schedule. This is a finite observation, not a proof of
    /// a general effectful source program.
    pub fn observe(
        &self,
        input: &PathInput,
        schedules: &[NamedSchedule<'_>],
        fuel: u64,
    ) -> Result<ReferenceObservation, BindError> {
        let selected = self.select(input);
        let observation =
            declared_read_path_reference::observe(&self.declaration, input, schedules, fuel)
                .map_err(BindError::Reference)?;
        match (&selected, &observation) {
            (Err(a), ReferenceObservation::Rejected(b)) if a == b => {}
            (
                Ok(id),
                ReferenceObservation::Selected {
                    index,
                    name,
                    acquisition,
                },
            ) => {
                let branch = self.branch(*id)?;
                if self.declaration.index(*id) != Some(*index)
                    || branch.plan().path != *name
                    || acquisition.open.as_ref().is_some_and(|o| o.path != *name)
                {
                    return Err(BindError::Identity);
                }
            }
            _ => return Err(BindError::Identity),
        }
        Ok(observation)
    }
}

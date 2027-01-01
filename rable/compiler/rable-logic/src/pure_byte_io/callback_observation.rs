//! Differential evidence for one schedule. The candidate must still be
//! independently bound to this proof before publication: observational
//! agreement alone never attests an image's provenance.
use super::{
    ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation, VerifiedPureByteIo,
};
use rable_semantics::{OwnByteStdioObservation, Stdin, Stdout, model_own_byte_stdio_callback};

impl VerifiedPureByteIo {
    /// Compare the actual checked callback return and write attempt on the
    /// given ELF bytes with the selected path of this sealed source proof.
    /// No executable is launched and this result conveys no admission.
    pub fn compare_own_byte_stdio_elf(
        &self,
        image: &[u8],
        fuel: u64,
        input: Stdin,
        output: Stdout,
    ) -> Result<OwnByteStdioObservation, String> {
        let run = model_own_byte_stdio_callback(image, fuel, input, output)?;
        let read = match input {
            Stdin::Byte(b) => ProofReadOutcome::Byte(b),
            Stdin::Eof => ProofReadOutcome::Eof,
            Stdin::Error => ProofReadOutcome::Error,
        };
        let success = output == Stdout::Success;
        let mut paths = self
            .observations()
            .iter()
            .filter(|o| o.read == Some(read) && o.write.is_none_or(|w| w.success == success));
        let path = paths.next().ok_or("missing source byte schedule")?;
        if paths.next().is_some() {
            return Err("ambiguous source byte schedule".into());
        }
        let exit = u8::try_from(run.stdio.elf.exit_arg)
            .map_err(|_| "own byte caller returned a noncanonical full word")?;
        let actual = ProofNormalObservation {
            read: Some(read),
            write: run.stdio.stdout.map(|w| ProofWriteObservation {
                byte: w.byte,
                success: w.outcome == Stdout::Success,
            }),
            return_value: ProofValue::U8(exit),
        };
        if run.stdio.stdin != Some(input) || run.stdio.elf.exit != exit || actual != *path {
            return Err("own byte machine observation differs from original source path".into());
        }
        match (input, run.callback, path.write) {
            (Stdin::Byte(b), Some(c), Some(w))
                if c.input == b && c.status == 0 && c.value == u64::from(w.byte) => {}
            (Stdin::Eof | Stdin::Error, None, None) => {}
            _ => return Err("own byte full callback return differs from source path".into()),
        }
        Ok(run)
    }
}

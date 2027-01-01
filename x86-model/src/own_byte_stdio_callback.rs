//! Exact decoded boundary of the own checked one-byte helper. No host
//! execution, supplied symbol address, or function result oracle.
use super::{
    CallWatch, Cpu, ElfStdioObservation, Instruction, K, M, R, Stdin, StdioPolicy, Stdout,
    byte_memory::Memory, byte_stdio, err, model_observed, pure_byte_helper_entry,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnByteCallback {
    pub input: u8,
    /// Full RAX and RDX captured on the actual return, before any caller instruction.
    pub status: u64,
    pub value: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnByteStdioObservation {
    pub stdio: ElfStdioObservation,
    pub helper_entry: u64,
    pub callback: Option<OwnByteCallback>,
}

#[derive(Clone, Copy)]
struct Pending {
    input: u8,
    continuation: u64,
    entry_sp: u64,
}

pub(super) struct Watch {
    pub(super) entry: u64,
    pending: Option<Pending>,
    completed: Option<OwnByteCallback>,
}

impl Watch {
    fn new(entry: u64) -> Self {
        Self {
            entry,
            pending: None,
            completed: None,
        }
    }

    fn call(&mut self, input: u8, arg: u64, continuation: u64, sp: u64) -> Result<(), String> {
        if self.pending.is_some()
            || self.completed.is_some()
            || arg != u64::from(input)
            || sp % 16 != 8
        {
            return err("own byte callback repeated, misaligned, or detached from read");
        }
        self.pending = Some(Pending {
            input,
            continuation,
            entry_sp: sp,
        });
        Ok(())
    }

    fn returned(&mut self, ret: bool, sp: u64, status: u64, value: u64) -> Result<(), String> {
        let p = self
            .pending
            .ok_or("own byte callback has no pending return")?;
        if !ret
            || p.entry_sp.checked_add(8) != Some(sp)
            || status != 0
            || value > u64::from(u8::MAX)
        {
            return err("own byte callback return frame or full checked result differs");
        }
        self.completed = Some(OwnByteCallback {
            input: p.input,
            status,
            value,
        });
        self.pending = None;
        Ok(())
    }

    pub(super) fn before(&self, i: &Instruction) -> Result<(), String> {
        if self.pending.is_some() && i.mnemonic() == M::Syscall {
            return err("own pure byte callback attempted a syscall before returning");
        }
        Ok(())
    }

    pub(super) fn entered(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if let Some(p) = self.pending {
            let sp = cpu.reg(R::RSP)?;
            // A nested private call may return normally below the caller's
            // stack. The outer return must restore exactly the captured IP/SP.
            if cpu.ip == p.continuation {
                self.returned(
                    i.mnemonic() == M::Ret,
                    sp,
                    cpu.reg(R::RAX)?,
                    cpu.reg(R::RDX)?,
                )?;
            } else if sp > p.entry_sp {
                return err("own byte callback escaped its captured return site");
            }
        }
        if cpu.ip == self.entry {
            let env = cpu
                .stdio
                .as_ref()
                .ok_or("missing byte-call stdio environment")?;
            let Some(Stdin::Byte(input)) = env.read else {
                return err("own byte callback entered without a completed data read");
            };
            if i.mnemonic() != M::Call || i.op0_kind() != K::NearBranch64 || env.write.is_some() {
                return err("own byte callback was not entered by a direct call before write");
            }
            self.call(input, cpu.reg(R::RDI)?, i.next_ip(), cpu.reg(R::RSP)?)?;
        }
        Ok(())
    }

    fn finish(
        &self,
        actual: Option<Stdin>,
        write: Option<byte_stdio::WriteObservation>,
    ) -> Result<(), String> {
        if self.pending.is_some() {
            return err("own byte callback did not return");
        }
        match (actual, self.completed, write) {
            (Some(Stdin::Byte(n)), Some(c), Some(w))
                if c.input == n && c.value == u64::from(w.byte) =>
            {
                Ok(())
            }
            (Some(Stdin::Eof | Stdin::Error), None, None) => Ok(()),
            _ => {
                err("own byte output attempt differs from actual callback return or terminal input")
            }
        }
    }
}

/// One finite schedule on original x86-64 ELF bytes. Resolves the fixed
/// helper from the image, observes the checked return and the byte offered
/// to write even when the write itself fails. No substitution of source
/// callback output, proof admission, or ELF publication.
pub fn model_own_byte_stdio_callback(
    bytes: &[u8],
    fuel: u64,
    stdin: Stdin,
    stdout: Stdout,
) -> Result<OwnByteStdioObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("own byte stdio model budget exceeded (inconclusive)");
    }
    let entry = pure_byte_helper_entry(bytes)?;
    let mut watch = Watch::new(entry);
    let (elf, environment, _, _, _) = model_observed(
        bytes,
        fuel,
        Some(Memory::new(0)?),
        Some(byte_stdio::Environment::new(StdioPolicy {
            stdin,
            stdout,
            allow_mmap_at_most: None,
        })),
        None,
        None,
        None,
        Some(CallWatch::OwnByte(&mut watch)),
    )?;
    let env = environment.ok_or("missing own byte stdio observation")?;
    watch.finish(env.read, env.write)?;
    Ok(OwnByteStdioObservation {
        stdio: ElfStdioObservation {
            elf,
            stdin: env.read,
            stdout: env.write,
        },
        helper_entry: entry,
        callback: watch.completed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_real_checked_byte_return_can_match_the_attempted_write() {
        let mut w = Watch::new(0x100);
        assert!(w.call(42, 0x100 + 42, 0x510, 0x808).is_err());
        assert!(w.call(42, 42, 0x510, 0x800).is_err());
        w.call(42, 42, 0x510, 0x808).unwrap();
        assert!(w.call(42, 42, 0x510, 0x808).is_err());
        for (is_ret, sp, status, value) in [
            (false, 0x810, 0, 7),
            (true, 0x808, 0, 7),
            (true, 0x810, 1 << 32, 7),
            (true, 0x810, 0, (1 << 32) + 7),
        ] {
            assert!(w.returned(is_ret, sp, status, value).is_err());
            assert!(w.completed.is_none());
        }
        assert!(w.finish(Some(Stdin::Byte(42)), None).is_err());
        w.returned(true, 0x810, 0, 7).unwrap();
        for outcome in [Stdout::Error, Stdout::Success] {
            let attempted = byte_stdio::WriteObservation { byte: 7, outcome };
            w.finish(Some(Stdin::Byte(42)), Some(attempted)).unwrap();
            assert!(
                w.finish(
                    Some(Stdin::Byte(42)),
                    Some(byte_stdio::WriteObservation { byte: 6, outcome })
                )
                .is_err()
            );
            assert!(w.finish(Some(Stdin::Eof), Some(attempted)).is_err());
        }
        assert!(w.call(42, 42, 0x510, 0x808).is_err());
        assert!(w.finish(Some(Stdin::Byte(42)), None).is_err());
        let none = Watch::new(0x100);
        none.finish(Some(Stdin::Eof), None).unwrap();
        none.finish(Some(Stdin::Error), None).unwrap();
        assert!(none.finish(Some(Stdin::Byte(42)), None).is_err());
        assert!(none.finish(None, None).is_err());
    }
}

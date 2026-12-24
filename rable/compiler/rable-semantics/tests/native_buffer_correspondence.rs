//! Explicit Linux test: compare the independent model with the actual
//! compiler-private native byte ABI. This driver is not generated Rable.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_semantics::memory_model::{
    Access::Owner, Cell::Byte, Element, Error, Event, Limits, Memory, Op, Place, Reservation,
};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

const MAX: u64 = 1024 * 1024;
const SLOTS: u32 = 16;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let path =
            std::env::temp_dir().join(format!("rable-native-buffer-model-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn command(program: &str, args: &[&str], cwd: &Path) {
    let output = Command::new(program)
        .args(args)
        .current_dir(cwd)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{program} {args:?}: {}\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

struct Generator {
    memory: Memory,
    script: String,
    steps: usize,
}

impl Generator {
    fn new() -> Self {
        Self {
            memory: Memory::new(Limits {
                elements_per_allocation: MAX,
                bytes: MAX * SLOTS as u64,
            }),
            script: String::new(),
            steps: 0,
        }
    }

    fn emit(&mut self, kind: &str, p: Place, a: u64, b: u64, expected: &str) {
        writeln!(
            self.script,
            "{{ {kind}, {}, {a}UL, {b}UL, {expected} }},",
            p.0
        )
        .unwrap();
    }

    fn step(&mut self, op: Op) {
        self.steps += 1;
        let before = self.memory.clone();
        let event = self.memory.step(&op);
        if event.is_err() {
            assert_eq!(self.memory, before);
        }
        let expected = match event {
            Ok(Event::Allocated(_)) => "1".into(), // positive, fresh token expected
            Ok(Event::Done) => "0".into(),
            Ok(Event::Value(Byte(x))) => x.to_string(),
            Err(Error::LayoutOverflow | Error::OutOfMemory) => "RB_LIMIT".into(),
            Err(Error::Shrink) => "RB_SHRINK".into(),
            Err(Error::Full) => "RB_FULL".into(),
            Err(Error::Uninitialized | Error::OutOfBounds) => "RB_UNINITIALIZED".into(),
            event => panic!("operation outside common domain: {op:?}: {event:?}"),
        };
        match op {
            Op::New(p, Element::Byte, n, Reservation::Available) => {
                self.emit("NEW", p, n, 0, &expected)
            }
            Op::Grow(p, n, Reservation::Available) => self.emit("GROW", p, n, 0, &expected),
            Op::Push(p, Byte(x)) => self.emit("PUSH", p, x as u64, 0, &expected),
            Op::Read(Owner(p), i) => self.emit("READ", p, i, 0, &expected),
            Op::Write(Owner(p), i, Byte(x)) => self.emit("WRITE", p, i, x as u64, &expected),
            Op::Drop(p) => self.emit("DROP", p, 0, 0, &expected),
            Op::Move(p, q) => self.emit("MOVE", p, q.0 as u64, 0, &expected),
            _ => panic!("operation outside common domain"),
        }
        // Check every observable byte and extent, not only the status; limited
        // actual prefix lengths keep the generated driver small.
        for n in 0..SLOTS {
            let p = Place(n);
            if let Some(s) = self.memory.observe(p) {
                let cap = s.capacity;
                let prefix = s.initialized.to_vec();
                self.emit("CAP", p, 0, 0, &cap.to_string());
                self.emit("LEN", p, 0, 0, &prefix.len().to_string());
                for (i, c) in prefix.iter().enumerate() {
                    let Byte(x) = c else { unreachable!() };
                    self.emit("READ", p, i as u64, 0, &x.to_string());
                }
            }
        }
    }

    fn cleanup(&mut self) {
        for p in (0..SLOTS).map(Place) {
            if self.memory.observe(p).is_some() {
                self.step(Op::Drop(p));
            }
        }
    }

    fn generate(&mut self) {
        // Fill exactly the supported concurrent profile.
        for p in (0..SLOTS).map(Place) {
            self.step(Op::New(p, Element::Byte, 1, Reservation::Available));
            self.step(Op::Push(p, Byte(p.0 as u8)));
        }
        self.cleanup();
        for seed in 0_u64..8 {
            let mut rng = seed;
            for _ in 0..256 {
                rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
                let bits = rng ^ (rng >> 27);
                let p = Place((bits % 4) as u32);
                let op = (bits >> 7) % 8;
                let n = match (bits >> 11) % 21 {
                    19 => MAX,
                    20 => MAX + 1,
                    n => n,
                };
                let idx = (bits >> 19) % 22;
                let value = Byte((bits >> 29) as u8);
                if self.memory.observe(p).is_none() {
                    self.step(Op::New(p, Element::Byte, n, Reservation::Available));
                    continue;
                }
                let secondary = Place((p.0 + 1) % 4);
                let action = match op {
                    0 | 1 => Op::Grow(p, n, Reservation::Available),
                    2 | 3 => Op::Push(p, value),
                    4 => Op::Read(Owner(p), idx),
                    5 => Op::Write(Owner(p), idx, value),
                    6 => Op::Drop(p),
                    _ if self.memory.observe(secondary).is_none() => Op::Move(p, secondary),
                    _ => Op::Read(Owner(p), idx),
                };
                self.step(action);
            }
            self.cleanup();
        }
    }
}

#[test]
#[ignore = "requires Linux rustc, C compiler and binutils; run explicitly"]
fn native_byte_buffer_against_reference() {
    let native = Path::new(env!("CARGO_MANIFEST_DIR")).join("../rable-runtime/native");
    let temp = Scratch::new();
    let dir = &temp.0;
    let mut generator = Generator::new();
    generator.generate();
    println!(
        "{} transitions, {} additional observation calls",
        generator.steps,
        generator.script.lines().count() - generator.steps
    );
    std::fs::write(dir.join("actions.inc"), generator.script).unwrap();
    std::fs::write(dir.join("driver.c"), include_str!("native_buffer_driver.c")).unwrap();

    // Compile the actual no_std artifact as in the runtime package. The driver
    // uses libc solely to report precise mismatch locations.
    command(
        "rustc",
        &[
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "opt-level=2",
            "-C",
            "panic=abort",
            "-C",
            "relocation-model=static",
            "-D",
            "warnings",
            native.join("linux-buffer.rs").to_str().unwrap(),
            "-o",
            "runtime.o",
        ],
        dir,
    );
    command(
        "cc",
        &[
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-no-pie",
            "-I",
            native.to_str().unwrap(),
            "driver.c",
            "runtime.o",
            "-o",
            "driver",
        ],
        dir,
    );
    command("./driver", &[], dir);
}

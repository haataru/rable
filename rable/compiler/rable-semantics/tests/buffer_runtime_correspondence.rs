//! Differential checks over the shared safe-Rust/logical domain. No compiler
//! admission, native code, solver or arbitrary pointer fabrication.
use rable_runtime::{BufferError, Limits as RuntimeLimits, OwnedBuffer};
use rable_semantics::memory_model::{
    Access::{Owner, View},
    Cell, Element, Error, Event, Limits, Loan, Memory, Mode, Op, Place, Reservation,
};
use std::fmt::Debug;

trait Scalar: Copy + Debug + Eq {
    const ELEMENT: Element;
    fn value(bits: u64) -> Self;
    fn cell(self) -> Cell;
}

impl Scalar for u8 {
    const ELEMENT: Element = Element::Byte;
    fn value(bits: u64) -> Self {
        bits as u8
    }
    fn cell(self) -> Cell {
        Cell::Byte(self)
    }
}

impl Scalar for u64 {
    const ELEMENT: Element = Element::Word;
    fn value(bits: u64) -> Self {
        bits
    }
    fn cell(self) -> Cell {
        Cell::Word(self)
    }
}

impl Scalar for () {
    const ELEMENT: Element = Element::Unit;
    fn value(_: u64) -> Self {}
    fn cell(self) -> Cell {
        Cell::Unit
    }
}

// Models a single live owner. Runtime quotas are per-buffer; model byte quota
// is global, so this restriction makes the budgets identical. Multiple owners
// and actual allocator-fault injection are tested separately by each component.
fn limits<T>() -> (Limits, RuntimeLimits) {
    let count = 17;
    let bytes = 12 * std::mem::size_of::<T>();
    (
        Limits {
            elements_per_allocation: count as u64,
            bytes: bytes as u64,
        },
        RuntimeLimits {
            max_elements: count,
            max_bytes: bytes,
        },
    )
}

fn error(e: BufferError) -> Error {
    match e {
        BufferError::LayoutOverflow => Error::LayoutOverflow,
        BufferError::WouldShrink => Error::Shrink,
        BufferError::LimitExceeded | BufferError::AllocationFailed => Error::OutOfMemory,
    }
}

fn done(m: &mut Memory, op: Op) {
    assert_eq!(m.step(&op), Ok(Event::Done), "{op:?}");
}

fn borrow(m: &mut Memory, p: Place, range: std::ops::Range<usize>, mode: Mode) -> Loan {
    match m.step(&Op::Borrow(p, range.start as u64..range.end as u64, mode)) {
        Ok(Event::Borrowed(l)) => l,
        outcome => panic!("expected borrow, got {outcome:?}"),
    }
}

// Rust slice get() reports None both for reserved-but-uninitialized and
// entirely out-of-capacity. Do not require a more detailed runtime diagnostic
// than the public operation provides.
fn read(
    m: &mut Memory,
    access: rable_semantics::memory_model::Access,
    idx: usize,
    value: Option<Cell>,
) {
    let before = m.clone();
    match (m.step(&Op::Read(access, idx as u64)), value) {
        (Ok(Event::Value(a)), Some(b)) => assert_eq!(a, b),
        (Err(Error::OutOfBounds | Error::Uninitialized), None) => (),
        (outcome, value) => panic!("read mismatch: {outcome:?} vs {value:?}"),
    }
    assert_eq!(*m, before);
}

fn observe<T: Scalar>(m: &Memory, owner: Place, buffer: Option<&OwnedBuffer<T>>) {
    let other = Place(1 - owner.0);
    assert!(m.observe(other).is_none());
    match (m.observe(owner), buffer) {
        (None, None) => (),
        (Some(s), Some(b)) => {
            assert_eq!(s.capacity, b.capacity() as u64);
            assert_eq!(s.element, T::ELEMENT);
            assert_eq!(
                s.initialized,
                b.initialized().iter().map(|x| x.cell()).collect::<Vec<_>>()
            );
        }
        (a, b) => panic!("owner presence mismatch: {a:?} vs {b:?}"),
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        // Fixed unsigned wrapping generator for portable replay.
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 ^ (self.0 >> 33)
    }
    fn index(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }
}

fn capacities(rng: &mut Rng) -> usize {
    match rng.index(23) {
        21 => isize::MAX as usize + 1,
        22 => usize::MAX,
        n => n,
    }
}

fn exercise<T: Scalar>(seed: u64) {
    let (model_limits, runtime_limits) = limits::<T>();
    let mut m = Memory::new(model_limits);
    let mut b: Option<OwnedBuffer<T>> = None;
    let mut owner = Place(0);
    let mut rng = Rng(seed);
    for _ in 0..384 {
        let before = m.clone();
        let kind = rng.index(10);
        let capacity = capacities(&mut rng);
        let value = T::value(rng.next());
        let index = rng.index(22);
        if let Some(buffer) = b.as_mut() {
            match kind {
                0 | 1 => {
                    let result = buffer.try_grow_to(capacity).map_err(error);
                    assert_eq!(
                        m.step(&Op::Grow(owner, capacity as u64, Reservation::Available)),
                        result.map(|()| Event::Done)
                    );
                    if result.is_err() {
                        assert_eq!(m, before);
                    }
                    assert_eq!(
                        m.observe(owner).unwrap().id,
                        before.observe(owner).unwrap().id
                    );
                }
                2 | 3 => {
                    let result = buffer.try_push(value);
                    let expected = result.map(|()| Event::Done).map_err(|returned| {
                        assert_eq!(returned, value);
                        Error::Full
                    });
                    assert_eq!(m.step(&Op::Push(owner, value.cell())), expected);
                    if expected.is_err() {
                        assert_eq!(m, before);
                    }
                }
                4 => read(
                    &mut m,
                    Owner(owner),
                    index,
                    buffer.initialized().get(index).map(|x| x.cell()),
                ),
                5 => {
                    let result = buffer.initialized_mut().get_mut(index);
                    let actual = m.step(&Op::Write(Owner(owner), index as u64, value.cell()));
                    if let Some(slot) = result {
                        *slot = value;
                        assert_eq!(actual, Ok(Event::Done));
                    } else {
                        assert!(matches!(
                            actual,
                            Err(Error::Uninitialized | Error::OutOfBounds)
                        ));
                        assert_eq!(m, before);
                    }
                }
                6 => {
                    let from = owner;
                    owner = Place(1 - owner.0);
                    done(&mut m, Op::Move(from, owner));
                    let moved = b.take().unwrap();
                    b = Some(moved);
                    assert_eq!(
                        m.observe(owner).unwrap().id,
                        before.observe(from).unwrap().id
                    );
                }
                7 => {
                    done(&mut m, Op::Drop(owner));
                    b.take().unwrap().release();
                }
                8 => {
                    let all = buffer.initialized();
                    let n = all.len();
                    let lo = rng.index(n + 1);
                    let hi = lo + rng.index(n - lo + 1);
                    // Nested ranges always overlap when both are nonempty.
                    let h1 = borrow(&mut m, owner, 0..n, Mode::Shared);
                    let h2 = borrow(&mut m, owner, lo..hi, Mode::Shared);
                    for i in 0..=n {
                        read(&mut m, View(h1), i, all.get(i).map(|x| x.cell()));
                        read(&mut m, View(h2), i, all[lo..hi].get(i).map(|x| x.cell()));
                    }
                    done(&mut m, Op::End(h2));
                    done(&mut m, Op::End(h1));
                }
                _ => {
                    let n = buffer.initialized().len();
                    let cut = rng.index(n + 1);
                    let (left, right) = buffer.initialized_mut().split_at_mut(cut);
                    let l = borrow(&mut m, owner, 0..cut, Mode::Exclusive);
                    let r = borrow(&mut m, owner, cut..n, Mode::Exclusive);
                    for (handle, slice) in [(l, left), (r, right)] {
                        for (i, slot) in slice.iter_mut().enumerate() {
                            read(&mut m, View(handle), i, Some(slot.cell()));
                            *slot = value;
                            done(&mut m, Op::Write(View(handle), i as u64, value.cell()));
                        }
                        read(&mut m, View(handle), slice.len(), None);
                    }
                    done(&mut m, Op::End(l));
                    done(&mut m, Op::End(r));
                }
            }
        } else {
            // Reserve in a vacant place once, compare outcomes before placing
            // the owner. Failed new must not consume a logical identity.
            match (
                m.step(&Op::New(
                    owner,
                    T::ELEMENT,
                    capacity as u64,
                    Reservation::Available,
                )),
                OwnedBuffer::<T>::try_with_capacity(capacity, runtime_limits),
            ) {
                (Ok(Event::Allocated(_)), Ok(buffer)) => {
                    b = Some(buffer);
                }
                (Err(a), Err(e)) => {
                    assert_eq!(a, error(e));
                    assert_eq!(m, before);
                }
                (a, b) => panic!("allocate mismatch: {a:?} vs {b:?}"),
            }
        }
        observe(&m, owner, b.as_ref());
    }
}

#[test]
fn byte_traces() {
    for seed in 0..32 {
        exercise::<u8>(seed);
    }
}
#[test]
fn word_traces() {
    for seed in 0..32 {
        exercise::<u64>(seed);
    }
}
#[test]
fn unit_traces() {
    for seed in 0..32 {
        exercise::<()>(seed);
    }
}

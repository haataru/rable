# Rable
Experimental clean-room Rust-like language with explicit contracts, typed control-flow MIR, proof admission and a Cranelift Linux x86-64 backend. This is a research prototype, not a production safety guarantee.

## Inspiration / Acknowledgments
The architectural concept of contracts, verifiable MIR and a formal model of x86-64 is inspired by [anthropics/rattle](https://github.com/anthropics/rattle). Rable is independently designed and implemented. AnTT-inspired refinement/contract reasoning is a research direction, not a claim of equivalence or reuse of Rattle's implementation.

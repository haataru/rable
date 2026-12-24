# Explicit dependent proof kernel

This auxiliary independently implemented research fragment demonstrates a smaller proof checker of explicit terms, without conflating SMT solver admission, proof search or Rattle/AnTT's far larger cubical calculus. It has a predicative universe hierarchy `Sort(i):Sort(i+1)` (no cumulative coercions), explicit typed dependent `Pi`/lambda/application, dependent `Sigma`/pair/projections, Nat/Bool/Unit/Empty and their eliminators, homogeneous equality with reflexivity and transport. Variables are zero-based de Bruijn indices. Binder domains are outside the binder; codomains and lambda bodies are under it. Type equality is beta/iota/projection/transport normalization and structural comparison. No arbitrary axioms, holes, recursive definitions, unchecked cast, or assumed theorem can be introduced into the closed-term checker. Exhausted budget or unsupported syntax means no acceptance.

Kernel public entry points `infer_closed` and `check_closed` start from an empty context, validate term shape, check types and universe bounds, and share a bounded normalization/typing budget. Internally, `shift(term, delta, cutoff, budget)`, `instantiate(body, value, budget)`, `normalize(term, budget)`, `validate_shape(term, budget)` must implement capture-avoiding substitution and fail on checked-index errors or resource exhaustion. In context lookup, index 0 refers to newest variable; its stored type must shift by index+1 to a current-context term. For Pi/Sigma the universe is the maximum of domain/codomain universe. Equality of values requires both operands checked at the specified well-formed type. `Refl` proves Eq T v v. Transport checks P : T -> Sort(i), e : Eq T a b, v : P a and returns P b. NatElim checks motive Nat -> Sort(i), zero case P zero, step (n:Nat)->(ih:P n)->P (succ n), scrutinee Nat, returning P scrutinee.

The additional intrinsic finite types live in `Sort(0)`. `false,true : Bool`,
`star : Unit`, and Empty has no introduction rule. BoolElim checks independent
premises `P : Pi Bool (Sort i)`, `f : P false`, `t : P true`, `b : Bool`,
returning `P b`. UnitElim checks `P : Pi Unit (Sort i)`, `s : P star`,
`u : Unit`, returning `P u`. EmptyElim checks `P : Pi Empty (Sort i)`,
`e : Empty`, returning `P e`. All motives are explicit function terms with
exact normalized domain/codomain, no hidden binder in the eliminator itself.
All operands are checked even if conversion will later discard a branch.
Computation is only `BoolElim P f t false -> f`, `BoolElim P f t true -> t`,
`UnitElim P s star -> s` after recursive normalization. EmptyElim and all
neutral eliminations remain stuck; there is no judgmental Unit eta, arbitrary
proof of Empty, or Bool constructor identification. Unit eta can instead be
proved with dependent elimination. These are intrinsic rules of this small
calculus, not a general user-defined inductive type mechanism or a machine-code
proof principle.

S-expression proof format: exactly `(theorem NAME TYPE PROOF)`; terms `(var N)`, `(sort N)`, `(pi A B)`, `(lam A body)`, `(app f x)`, `(sigma A B)`, `(pair Sigma a b)`, `(fst p)`, `(snd p)`, atoms `nat`, `zero`, `bool`, `false`, `true`, `unit`, `star`, `empty`, `(succ n)`, `(nat-elim motive base step scrutinee)`, `(bool-elim motive false-case true-case scrutinee)`, `(unit-elim motive star-case scrutinee)`, `(empty-elim motive scrutinee)`, `(eq type lhs rhs)`, `(refl type value)`, `(transport type from to motive proof value)`. All binders explicit, no inference holes. CLI `rable prove FILE` checks theorem type and explicit proof; errors fail closed. Example proof terms should mirror independently authored Lean statements with clear correspondence. Neither model proves the compiler implementation itself. Integration with actual MIR proof obligations is future work until a sound translation and independently checkable proof certificates exist.

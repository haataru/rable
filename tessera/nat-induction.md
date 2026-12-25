# Prove that zero is a left identity for addition

Open [left_identity.rmodule](examples/left_identity.rmodule) beside this page.
The goal is that `zero + n = n` for **every** natural number `n`, not only
for the input 2 in the last declaration.

## Read the terms

Tessera uses prefix notation. `(app (app add a) b)` applies `add` to `a`,
then to `b`; below we write the result as `a + b`.
`(pi n nat P)` asks for a proof of `P` for every natural `n`.
`(lam n nat body)` supplies one by taking an arbitrary `n`.
`(eq nat x y)` is a type: its inhabitants are proofs that `x = y`.
`(refl nat x)` proves `x = x`, including goals whose two sides compute
to that same expression.

## Decide when you need induction

The definition of `add` uses `nat-elim` on its **second** argument:

    a + zero   computes to   a
    a + succ b computes to   succ (a + b)

This makes `n + zero = n` true by computation, even for an unknown `n`.
For `zero + n = n`, neither rule can run until the shape of `n` is known.
The theorem `leftIdentity` therefore uses induction. The module names the
goal at each index `ZeroPlus n`.

- **Base:** substitute `zero` for `n`. Both sides compute to `zero`, so
  `(refl nat zero)` suffices.
- **Step:** suppose `ih` proves `zero + k = k`. The goal at `succ k`
  computes to `succ (zero + k) = succ k`. Use `succCong` to lift
  the equality `ih` through one application of `succ`.

Why does `succCong` work? Given `e : x = y`, take the family of statements
`P(j) = (succ x = succ j)`. We have `P(x)` by reflexivity. The expression
`(transport nat x y P e value)` uses `e` to turn a proof `value : P(x)`
into a proof of `P(y)`. No rule tells the checker to assume that successors
are equal.

## Run both sides of the lesson

In the `tessera/` directory, run:

```sh
cargo run --locked -- check examples/left_identity.rmodule
cargo run --locked -- check examples/false_induction.rmodule
```

The first command should exit 0. Its final declaration, `zeroPlusTwo`, applies
the general theorem to 2.

The second command **should exit 1**. Its claim is that every natural is
zero. The base is true, but in the step it returns `ih : k = zero` where a
proof of `succ k = zero` is required. At `k = zero`, for example, that
would say `1 = 0`. Tessera checks the supplied term; it does not search for
this counterexample. These results concern natural numbers in Tessera, not
overflow or arithmetic in a Rable executable.

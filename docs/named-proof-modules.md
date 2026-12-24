# Explicit named proof modules (experimental)

A module is a closed sequence of definitions and theorems, one file, with no side effects or external imports. It elaborates into the existing checked de Bruijn calculus; no axioms or admitted holes, no inference shortcuts, no unchecked declaration references. All declarations are checked in sequence. Earlier checked values can be used as transparent closed terms, and lexical binders shadow globals. Forward references, duplicate globals, reserved identifiers and recursion are rejected. There is no separate evaluation meaning for `theorem` versus `def`. Both require an explicit type and checked term. No theorem declaration proves the implementation of the compiler; this is a standalone explicit dependent proof fragment.

```
(module basics
  (def identity (pi A (sort 0) (pi x A A))
    (lam A (sort 0) (lam x A x)))
  (theorem zeroIdentity (eq nat (app (app identity nat) zero) zero)
    (refl nat zero)))
```

Term atoms: `nat`, `zero`, `bool`, `false`, `true`, `unit`, `star`, `empty` and valid scoped identifiers. All other terms use the same explicit constructors and arities as the kernel, except `(pi NAME DOMAIN BODY)`, `(lam NAME DOMAIN BODY)` and `(sigma NAME DOMAIN BODY)`. Domain is elaborated before introducing the binder. Names are ASCII identifiers and cannot be reserved keywords. A global reference expands to the prior checked *closed* value, not its type. Lexical references use nearest enclosing binder, including shadowing. All position errors use input byte offsets. Explicit `(var ...)` is not accepted. The parser, elaborator, and kernel enforce conservative resource limits; exhaustion never admits the module. No arbitrary file access or execution belongs to module checking.

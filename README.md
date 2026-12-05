# @quokkaquery/dtt

> Built and maintained by [QuokkaQuery](https://quokkaquery.com). Source on [GitHub](https://github.com/Nodlume/dtt).

**Strongly typed Lean-style Dependent Type Theory** in TypeScript. Propositions are types, proofs are terms, and a small trusted kernel verifies that every proof term inhabits the type it claims. Declare axioms, definitions, theorems, and inductive types directly in TypeScript with compile-time arity-checked symbol and recursor handles — zero string parsing and zero runtime dependencies.

It is the counterpart of [`@quokkaquery/fol`](https://www.npmjs.com/package/@quokkaquery/fol): that package states and evaluates classical first-order formulas, while `@quokkaquery/dtt` constructs and kernel-checks formal proofs over universes (`Prop`, `Type`, `Type n`), dependent function types (`∀` / `Pi`), inductive types, recursors, and dependent pairs (`Sigma`).

## Features

- **Compile-time handle safety**: `ConstSym` (0-ary types/constants usable directly as `Term`s), `FnSym<N>` (fixed-arity callable handles that also pass unapplied as first-class function terms), and static distinction between universe-indexed `LargeRecSym<N>` (`Nat.rec(0)(...)`, `Eq.rec(1)(...)`) and Prop-only `SmallRecSym<N>` (`Or.rec(...)`, `Exists.rec(...)`).
- **Ergonomic dependent telescopes**: multi-binder `forall`, `fun`, `exists`, `ctor`, and `env.axiom` / `env.def` / `env.theorem` / `env.inductive` infer `FVar` parameters across dependent binder lists without nested callback pyramids.
- **Trusted Lean-style kernel**: plain-data, readonly, JSON-serialisable `Term` AST (`Sort`, `BVar`, `FVar`, `Const`, `App`, `Lam`, `Pi`, `Let`), impredicative `Prop`, positivity-checked inductive families with indices, generated recursors (`I.rec`), beta/delta/zeta/iota reduction, eta equivalence, and proof irrelevance.
- **Self-checked programmatic prelude**: `True`, `False`, `Not`, `And`, `Or`, `Iff`, `Exists`, `Eq`, `rfl`, `absurd`, `congrArg`, `trivial`, `Nat` (`add`, `mul`, `pred`), `Bool` (`not`), `Prod` (`fst`, `snd`), and `Sigma` (`fst`, `snd`) — built from an empty `Environment` with zero axioms.
- **Bounded proof synthesis**: `prove` / `env.prove` searches constructive proofs and inhabitants over ground and finite-domain goals and checks every synthesized candidate through `env.check`.

## Install

```bash
npm install @quokkaquery/dtt
```

## Quick start

```ts
import { Environment, Eq, Nat, Prop, Type, congrArg, fun, lam, nat, print } from "@quokkaquery/dtt";

const env = Environment.withPrelude();

const Person = env.axiom("Person", Type);
const Human = env.axiom("Human", [["_", Person]], Prop);
const Mortal = env.axiom("Mortal", [["_", Person]], Prop);
const socrates = env.axiom("socrates", Person);
const all_mortal = env.axiom("all_mortal", [["x", Person], ["_", (x) => Human(x)]], (x) => Mortal(x));
const socrates_human = env.axiom("socrates_human", Human(socrates));

const socrates_mortal = env.theorem(
  "socrates_mortal",
  Mortal(socrates),
  all_mortal(socrates, socrates_human),
);

print(env.typeOf(socrates_mortal));               // "Mortal socrates"
print(env.normalize(Nat.add(nat(2), nat(2))));    // "4"

// Induction with Nat.rec(0); Nat.succ passes unapplied to congrArg without ceremony:
const zero_add = env.theorem(
  "zero_add",
  [["n", Nat]],
  (n) => Eq(Nat, Nat.add(nat(0), n), n),
  (n) =>
    Nat.rec(0)(
      lam("k", Nat, (k) => Eq(Nat, Nat.add(nat(0), k), k)),
      Eq.refl(Nat, nat(0)),
      fun([["k", Nat], ["ih", (k) => Eq(Nat, Nat.add(nat(0), k), k)]], (k, ih) =>
        congrArg(Nat, Nat, Nat.add(nat(0), k), k, Nat.succ, ih),
      ),
      n,
    ),
);

print(env.typeOf(zero_add));                      // "∀ n : Nat, Eq Nat (Nat.add 0 n) n"
```

## What corresponds to what in Lean 4

| Lean 4 | `@quokkaquery/dtt` |
|---|---|
| `Expr` (`bvar`, `fvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`) | `Term`, a readonly JSON-serialisable discriminated union on `kind` |
| `Prop`, `Type`, `Type 1`, `Sort u` | `Prop`, `Type`, `typeN(1)`, `sort(u)` with concrete universe levels |
| `axiom`, `def`, `theorem`, `inductive` | `env.axiom`, `env.def`, `env.theorem`, `env.inductive` returning typed handles |
| Kernel type checker, `whnf`, definitional equality | `env.infer`, `env.check`, `env.hasType`, `env.whnf`, `env.normalize`, `env.isDefEq` |
| `@I.rec.{u}` (large elimination) vs `@I.rec` (Prop-only) | `LargeRecSym<N>` (`Nat.rec(0)(...)`) vs `SmallRecSym<N>` (`Or.rec(...)`), enforced by `tsc` |
| `@f a b` (explicit arguments) | `f(a, b)` with compile-time tuple arity checking (`FnSym<N>`) |
| Elaborator, tactics, `match`, implicit arguments, universe polymorphism | Not included |

## Examples

`examples/` pairs four TypeScript modules with Lean 4 counterparts stating the same declarations and proof terms:

| File | Contents |
|---|---|
| `examples/first_order.ts` / `.lean` | First-order syllogisms (Socrates, `∀ x, ∃ y, Parent y x`, existential elimination, De Morgan) |
| `examples/logic.ts` / `.lean` | Constructive propositional tautologies (`And`, `Or`, `Not`, `Iff`, `False.elim`) |
| `examples/natural_numbers.ts` / `.lean` | Numerals, recursor computation, and computational equalities via `Eq.refl` |
| `examples/induction.ts` / `.lean` | `zero_add`, `succ_add`, `add_comm` via `Nat.rec(0)`, constructor distinctness via `Nat.rec(1)`, and indexed `Le` |

Side by side from `induction`:

```ts
// examples/induction.ts
export const zero_add = env.theorem(
  "zero_add",
  [["n", Nat]],
  (n) => Eq(Nat, Nat.add(nat(0), n), n),
  (n) =>
    Nat.rec(0)(
      lam("k", Nat, (k) => Eq(Nat, Nat.add(nat(0), k), k)),
      Eq.refl(Nat, nat(0)),
      fun([["k", Nat], ["ih", (k) => Eq(Nat, Nat.add(nat(0), k), k)]], (k, ih) =>
        congrArg(Nat, Nat, Nat.add(nat(0), k), k, Nat.succ, ih),
      ),
      n,
    ),
);
```

```lean
-- examples/induction.lean
theorem zero_add (n : Nat) : @Eq Nat (Nat.add 0 n) n :=
  @Nat.rec (fun k : Nat => @Eq Nat (Nat.add 0 k) k)
    (@Eq.refl Nat 0)
    (fun (k : Nat) (ih : @Eq Nat (Nat.add 0 k) k) => @congrArg Nat Nat (Nat.add 0 k) k Nat.succ ih)
    n
```

Every `examples/*.ts` module runs inside the Vitest suite and is both type-checked by TypeScript and verified by the kernel.

## Gotchas

- **Every argument is explicit.** `And.intro(p, q, hp, hq)` corresponds to Lean's `@And.intro p q hp hq`; `Eq(Nat, a, b)` takes the type `Nat` explicitly.
- **Unapplied `FnSym` handles are valid `TermInput`s.** Pass `Nat.succ` directly into higher-order positions (`congrArg(Nat, Nat, a, b, Nat.succ, h)`) without `.term`.
- **`LargeRecSym` vs `SmallRecSym` is enforced at compile time.** Data types and subsingleton propositions (`Nat.rec`, `Bool.rec`, `And.rec`, `Eq.rec`, `Prod.rec`, `Sigma.rec`) take a universe level (`0` for `Prop`, `1` for `Type`): `Nat.rec(0)(motive, base, step, n)`. Disjunction and existential recursors (`Or.rec`, `Exists.rec`) eliminate only into `Prop` and take no universe level.
- **Wrap multi-field constructors in `ctor(fields, result?)`.** In `env.inductive`, 0-field constructors use `{}` (or `{ result: Self(...) }` when indexed), while constructors with fields use `ctor([["head", α], ["tail", Self(α)]])` so TypeScript tracks the exact constructor arity `numParams + numFields`.
- **`Nat.add` and `Nat.mul` recurse on the second argument.** `Nat.add(n, nat(0))` reduces definitionally to `n`, whereas `Nat.add(nat(0), n)` is stuck on `n` and requires induction via `Nat.rec(0)`.
- **Definitions vs theorems.** `theorem` requires a `Prop` (`Sort 0`) and never unfolds during reduction (proof irrelevance equates any two proofs of the same proposition); use `def` for computational data.

## API

See [API.md](./API.md) for full type signatures, handle specifications, inductive rules, and prelude tables.

## Development

```bash
npm run typecheck    # tsc --noEmit
npm run build        # tsc -> dist/
npm test             # vitest run
npm run test:watch   # vitest watch
```

## License

MIT © [QuokkaQuery](https://quokkaquery.com)

---

Part of the open-source tooling behind [QuokkaQuery](https://quokkaquery.com).

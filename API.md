# @quokkaquery/dtt — API Reference

Strongly typed Lean-style Dependent Type Theory in TypeScript (`0.2.0`): plain-data `Term` AST, compile-time arity-checked symbol and recursor handles, multi-binder dependent telescopes, a trusted type-checking kernel with inductive families and recursors, a Lean-style printer, a self-checked programmatic prelude, and bounded proof synthesis. Zero runtime dependencies.

Proofs are explicit kernel terms (`@And.intro a b ha hb` in Lean 4 corresponds to `And.intro(a, b, ha, hb)`).

```ts
import {
  Environment,
  Prop,
  Type,
  Nat,
  Eq,
  And,
  Or,
  congrArg,
  forall,
  fun,
  exists,
  ctor,
  nat,
  print,
  prove,
} from "@quokkaquery/dtt";
```

## Kernel AST & Declarations (`types.ts`)

```ts
type Term = Sort | BVar | FVar | Const | App | Lam | Pi | Let;

interface Sort<L extends number = number> { readonly kind: "sort"; readonly level: L } // 0 = Prop, 1 = Type, n+1 = Type n
interface BVar  { readonly kind: "bvar";  readonly index: number }                     // de Bruijn index, 0 = nearest binder
interface FVar  { readonly kind: "fvar";  readonly name: string }                      // hypothesis typed by a Context
interface Const { readonly kind: "const"; readonly name: string; readonly levels: readonly number[] }
interface App   { readonly kind: "app";   readonly fn: Term; readonly arg: Term }
interface Lam   { readonly kind: "lam";   readonly name: string; readonly type: Term; readonly body: Term }
interface Pi    { readonly kind: "pi";    readonly name: string; readonly type: Term; readonly body: Term }
interface Let   { readonly kind: "let";   readonly name: string; readonly type: Term; readonly value: Term; readonly body: Term }

interface Local { readonly name: string; readonly type: Term }
type Context = readonly Local[]; // oldest first

type Declaration = AxiomDecl | DefDecl | TheoremDecl | InductiveDecl | CtorDecl | RecDecl;

interface InductiveSpec {
  readonly name: string;
  readonly numParams: number;
  readonly type: Term;                                                // ∀ params, ∀ indices, Sort l
  readonly ctors: ReadonlyArray<{ readonly name: string; readonly type: Term }>;
}
```

Every `Term` node is readonly and JSON-serialisable.

## Typed Handles & `TermInput` (`term.ts`)

```ts
interface ConstSym extends Const {
  readonly arity: 0;
  readonly term: Const;
}

interface FnSym<N extends number = number> {
  (...args: TupleOf<TermInput, N>): Term;
  readonly kind: "sym";
  readonly name: string;
  readonly arity: N;
  readonly term: Const;
}

interface VarSym {
  (...args: TermInput[]): Term;
  readonly kind: "sym";
  readonly name: string;
  readonly term: Const;
}

interface LargeRecSym<N extends number = number> {
  (level: number): FnSym<N>;
  readonly kind: "rec_sym";
  readonly name: string;
  readonly arity: N;
  readonly largeElim: true;
  at(level: number): Const;
}

interface SmallRecSym<N extends number = number> extends FnSym<N> {
  readonly largeElim: false;
}

type AnySym = ConstSym | SymRef;
type NamedSym = AnySym | LargeRecRef;
type TermInput = Term | AnySym;

toTerm(input: TermInput): Term
isHandle(value: unknown): value is NamedSym
constSym(name: string, ...levels: number[]): ConstSym
fnSym<N extends number>(name: string, arity: N, ...levels: number[]): FnSym<N>
varSym(name: string, ...levels: number[]): VarSym
largeRecSym<N extends number>(name: string, arity: N): LargeRecSym<N>
smallRecSym<N extends number>(name: string, arity: N): SmallRecSym<N>
```

- **`ConstSym` (`Arity = 0`)**: extends `Const`, so 0-ary handles (`Nat`, `Bool`, `True`, `False`, `Person`, `socrates`) are directly assignable to `Term` and `TermInput` while rejecting function calls (`Nat(x)` is a compile error).
- **`FnSym<N>` (`Arity >= 1`)**: enforces exact tuple arity `N` when called (`Nat.add(a, b)`), throws `TypeError` at runtime if invoked from untyped JS with the wrong argument count, AND unwraps via `toTerm` when passed unapplied as a first-class function term (`congrArg(Nat, Nat, a, b, Nat.succ, h)`).
- **`LargeRecSym<N>` vs `SmallRecSym<N>`**: recursors with `largeElim: true` (`Nat.rec`, `Eq.rec`, `And.rec`, `Bool.rec`, `Prod.rec`, `Sigma.rec`) require a universe level `u` first (`Nat.rec(0)(motive, base, step, n)`), whereas recursors with `largeElim: false` (`Or.rec`, `Exists.rec`) take no universe level (`Or.rec(a, b, motive, left, right, h)`). Passing a level to `Or.rec` or omitting the level on `Nat.rec` is a compile error.

## Term & Telescope Builders (`term.ts`)

```ts
// Universes & atoms (levels bounded by MAX_UNIVERSE_LEVEL = 1_000_000)
const MAX_UNIVERSE_LEVEL: 1_000_000
Prop: Sort<0>       Type: Sort<1>       typeN(n: number): Sort<number>       sort<L extends number>(level: L): Sort<L>
constant(name: string, ...levels: number[]): Const
fvar(name: string): FVar
nat(n: number): Term                                                  // Nat.succ (… Nat.zero)

// Application & single binders
app(fn: TermInput, ...args: TermInput[]): Term                        // left-nested
lam(name: string, type: TermInput, body: (x: FVar) => TermInput): Lam
pi(name: string, type: TermInput, body: (x: FVar) => TermInput): Pi
arrow(first: TermInput, ...rest: TermInput[]): Term                   // a → b → c, right-nested
letIn(name: string, type: TermInput, value: TermInput, body: (x: FVar) => TermInput): Let

// Multi-binder dependent telescopes (up to 8 typed FVar tuple slots + variadic fallback)
forall(binders, body): Pi
fun(binders, body): Lam
exists(name: string, domain: TermInput, body: (x: FVar) => TermInput): Term
exists(binders, body): Term
ctor(fields, result): CtorSpec<NumFields>

// Logical & equality notation shorthands
not(p: TermInput): Term                                               // Not p
and(p: TermInput, q: TermInput, ...rest: TermInput[]): Term           // right-nested And
or(p: TermInput, q: TermInput, ...rest: TermInput[]): Term            // right-nested Or
iff(p: TermInput, q: TermInput): Term                                 // Iff p q
eq(alpha: TermInput, a: TermInput, b: TermInput): Term                // Eq α a b
neq(alpha: TermInput, a: TermInput, b: TermInput): Term               // Not (Eq α a b)

// De Bruijn & structural inspection
instantiate(body: TermInput, value: TermInput): Term
abstract(term: TermInput, name: string): Term
piOver(locals: readonly Local[], body: TermInput): Term
lamOver(locals: readonly Local[], body: TermInput): Term
equals(a: TermInput, b: TermInput): boolean                           // alpha-equivalence (ignores binder hints)
spine(term: TermInput): [head: Term, args: Term[]]
hasLooseBVar(term: TermInput, index?: number): boolean
isClosed(term: TermInput): boolean
freeVars(term: TermInput): Set<string>
constants(term: TermInput): Set<string>
freshName(hint: string, taken: (name: string) => boolean): string
```

Example dependent telescopes:

```ts
forall([["α", Type], ["x", (α) => α]], (α, x) => Eq(α, x, x));
fun([["α", Type], ["x", (α) => α]], (_α, x) => x);
```

## Environment (`env.ts`)

```ts
interface KernelOptions {
  readonly maxSteps?: number;  // reduction/defEq step cap per kernel query (default 200_000)
  readonly maxDepth?: number;  // structural recursion depth cap per kernel query (default 2048)
}

class Environment {
  constructor(options?: KernelOptions)                                // empty base (zero declarations)
  static withPrelude(options?: KernelOptions): Environment            // independent clone of the checked prelude
  clone(): Environment

  // Lookup (accepts declaration name string or any symbol/recursor handle)
  get(target: string | NamedSym): Declaration | undefined
  has(target: string | NamedSym): boolean
  names(): string[]
  typeOf(target: string | NamedSym, ...levels: number[]): Term

  // Strongly typed handle-returning declarations
  axiom(name: string, type: TermInput): ConstSym
  axiom(name: string, binders, retType): FnSym<Binders["length"]>

  def(name: string, type: TermInput, value: TermInput): ConstSym
  def(name: string, binders, retType, body): FnSym<Binders["length"]>

  theorem(name: string, prop: TermInput, proof: TermInput): ConstSym
  theorem(name: string, binders, prop, proof): FnSym<Binders["length"]>

  inductive(options): InductiveBundle<...>

  // Low-level AST declaration methods (chainable)
  addAxiom(name: string, type: TermInput): this
  addDefinition(name: string, type: TermInput, value: TermInput): this
  addTheorem(name: string, type: TermInput, value: TermInput): this
  addInductive(spec: InductiveSpec | InductiveSpecInput): this

  // Kernel queries & reduction
  infer(term: TermInput, ctx?: Context): Term
  check(term: TermInput, type: TermInput, ctx?: Context): void        // throws TypeCheckError
  hasType(term: TermInput, type: TermInput, ctx?: Context): boolean
  whnf(term: TermInput, ctx?: Context): Term
  normalize(term: TermInput, ctx?: Context): Term
  isDefEq(a: TermInput, b: TermInput, ctx?: Context): boolean
  prove(goal: TermInput, options?: ProveOptions): Term | null
}

class TypeCheckError extends Error { declaration?: string }
```

- Every declaration method is **transactional**: on `TypeCheckError`, the environment rolls back cleanly.
- `whnf`, `normalize`, and `isDefEq` type-check their inputs first and throw `TypeCheckError` on ill-typed terms, ensuring termination.
- Definitional equality covers beta, definition unfolding (delta), `let` (zeta), recursor computation (iota), function eta, and proof irrelevance. Theorems are opaque (`TheoremDecl` values are never unfolded).

### Declaring Inductive Types (`env.inductive`)

```ts
const Vec = env.inductive({
  name: "Vec",
  universe: Type,                                                     // optional, defaults to Type
  params: [["α", Type]],
  indices: [["_", Nat]],
  ctors: (Self, α) => ({
    nil: { result: Self(α, nat(0)) },                                 // 0 fields -> Vec.nil: FnSym<1>
    cons: ctor(
      [
        ["n", Nat],
        ["head", α],
        ["tail", (n) => Self(α, n)],
      ],
      (n) => Self(α, Nat.succ(n)),                                    // 3 fields -> Vec.cons: FnSym<4>
    ),
  }),
});
// Vec: FnSym<2> & { nil: FnSym<1>; cons: FnSym<4>; ctors: { nil: FnSym<1>; cons: FnSym<4> }; rec: LargeRecSym<6> }
```

For `inductive I (params) : ∀ indices, Sort l`, the kernel generates:

```
I.rec.{u} : ∀ params (motive : ∀ indices, I params indices → Sort u)
              (one minor premise per constructor: fields followed by an induction hypothesis per recursive field)
              indices (t : I params indices), motive indices t
```

where `RecArity = numParams + 1 (motive) + numMinors + numIndices + 1 (major)`.

- Data types (`Type`, `Type n`) and subsingleton propositions (`False`, `True`, `And`, `Iff`, `Eq`) allow large elimination (`LargeRecSym<N>`).
- Propositions with multiple constructors (`Or`, `Le`) or non-index data witnesses (`Exists`) eliminate into `Prop` only (`SmallRecSym<N>`).

## Printing (`print.ts`) & Proof Synthesis (`prove.ts`)

```ts
print(term: TermInput, options?: { notation?: boolean; ascii?: boolean }): string
prove(env: Environment, goal: TermInput, options?: { ctx?: Context; maxDepth?: number; maxCandidates?: number }): Term | null
```

- `print` formats terms in Lean-style syntax (`∀`, `∃`, `→`, `↔`, `∧`, `∨`, `¬`, numerals), renaming binders to avoid capture (`x_1`) and printing unused binders as `_`. Pass `{ notation: false }` for raw constant applications or `{ ascii: true }` for ASCII operators.
- `prove` performs bounded constructive backward-chaining search and verifies any candidate through `env.check` before returning it.

## Programmatic Prelude (`prelude.ts`)

All handles below are exported individually and grouped on `prelude`:

| Handle | Arity / Members |
|---|---|
| `True` | `ConstSym` + `True.intro: ConstSym`, `True.rec: LargeRecSym<3>` |
| `False` | `ConstSym` + `False.elim: FnSym<2>`, `False.rec: LargeRecSym<2>` |
| `Not` | `FnSym<1>` (`def Not (a : Prop) : Prop := a → False`) |
| `And` | `FnSym<2>` + `And.intro: FnSym<4>`, `And.left: FnSym<3>`, `And.right: FnSym<3>`, `And.rec: LargeRecSym<5>` |
| `Or` | `FnSym<2>` + `Or.inl: FnSym<3>`, `Or.inr: FnSym<3>`, `Or.elim: FnSym<6>`, `Or.rec: SmallRecSym<6>` |
| `Iff` | `FnSym<2>` + `Iff.intro: FnSym<4>`, `Iff.mp: FnSym<3>`, `Iff.mpr: FnSym<3>`, `Iff.rec: LargeRecSym<5>` |
| `trivial`, `absurd` | `trivial: ConstSym`, `absurd: FnSym<4>` |
| `Exists` | `FnSym<2>` + `Exists.intro: FnSym<4>`, `Exists.elim: FnSym<5>`, `Exists.rec: SmallRecSym<5>` |
| `Eq` | `FnSym<3>` + `Eq.refl: FnSym<2>`, `Eq.subst: FnSym<6>`, `Eq.symm: FnSym<4>`, `Eq.trans: FnSym<6>`, `Eq.rec: LargeRecSym<6>` |
| `rfl`, `congrArg` | `rfl: FnSym<2>`, `congrArg: FnSym<6>` |
| `Nat` | `ConstSym` + `Nat.zero: ConstSym`, `Nat.succ: FnSym<1>`, `Nat.add: FnSym<2>`, `Nat.mul: FnSym<2>`, `Nat.pred: FnSym<1>`, `Nat.rec: LargeRecSym<4>` |
| `Bool` | `ConstSym` + `Bool.false: ConstSym`, `Bool.true: ConstSym`, `Bool.not: FnSym<1>`, `Bool.rec: LargeRecSym<4>` |
| `Prod` | `FnSym<2>` + `Prod.mk: FnSym<4>`, `Prod.fst: FnSym<3>`, `Prod.snd: FnSym<3>`, `Prod.rec: LargeRecSym<5>` |
| `Sigma` | `FnSym<2>` + `Sigma.mk: FnSym<4>`, `Sigma.fst: FnSym<3>`, `Sigma.snd: FnSym<3>`, `Sigma.rec: LargeRecSym<5>` |

`registerPrelude(env)` installs and kernel-checks the full prelude onto an empty `Environment`.

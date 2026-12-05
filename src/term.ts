import type { App, Const, FVar, Lam, Let, Local, Pi, Sort, Term } from "./types.js";

// ── Typed symbol & recursor handles ─────────────────────────────────────────

/** Fixed-length tuple of `N` elements of type `T` (falls back to `T[]` when `N` is wide `number`). */
export type TupleOf<T, N extends number, Acc extends T[] = []> = number extends N
  ? T[]
  : Acc["length"] extends N
    ? Acc
    : TupleOf<T, N, [...Acc, T]>;

/** Structural reference shape carried by callable symbol handles (`FnSym`, `SmallRecSym`, `VarSym`). */
export interface SymRef {
  readonly kind: "sym";
  readonly name: string;
  readonly arity?: number;
  readonly term: Const;
}

/** A 0-ary constant or type symbol handle, directly usable as a `Const` (`Term`). */
export interface ConstSym extends Const {
  readonly arity: 0;
  readonly term: Const;
}

/**
 * A fixed-arity (`N >= 1`) callable symbol handle.
 * Can be called with `N` `TermInput` arguments (`Nat.succ(n)`) OR passed unapplied as a `TermInput` (`congrArg(..., Nat.succ, h)`).
 */
export interface FnSym<N extends number = number> extends SymRef {
  (...args: TupleOf<TermInput, N>): Term;
  readonly arity: N;
}

/** A variadic callable symbol handle for constants without a fixed static arity. */
export interface VarSym extends SymRef {
  (...args: TermInput[]): Term;
}

/** Any symbol handle usable directly as a `TermInput` (`ConstSym`, `FnSym<N>`, `SmallRecSym<N>`, `VarSym`). */
export type AnySym = ConstSym | SymRef;

/** Maps compile-time arity `N` (`0` vs `>= 1`) to `ConstSym` or `FnSym<N>`. */
export type Sym<N extends number = number> = 0 extends N
  ? number extends N
    ? ConstSym | FnSym<number>
    : ConstSym
  : FnSym<N>;

/**
 * A recursor handle with `largeElim: true` (`Nat.rec`, `Eq.rec`, `And.rec`, `Bool.rec`, `Prod.rec`, `Sigma.rec`, ...).
 * Requires a motive universe level `u` (`0` for `Prop`, `1` for `Type`, `n + 1` for `Type n`)
 * before applying its `N` arguments: `Nat.rec(0)(motive, zeroCase, succCase, n)`.
 */
export interface LargeRecSym<N extends number = number> {
  (level: number): FnSym<N>;
  readonly kind: "rec_sym";
  readonly name: string;
  readonly arity: N;
  readonly largeElim: true;
  /** The unapplied constant `I.rec.{level}` at universe `level`. */
  at(level: number): Const;
}

/** Structural supertype of all `LargeRecSym<N>` handles regardless of arity `N`. */
export interface LargeRecRef {
  (level: number): SymRef;
  readonly kind: "rec_sym";
  readonly name: string;
  readonly arity: number;
  readonly largeElim: true;
  at(level: number): Const;
}

/**
 * A recursor handle with `largeElim: false` (`Or.rec`, `Exists.rec`, ...).
 * Eliminates into `Prop` only and takes no universe level: `Or.rec(a, b, motive, leftCase, rightCase, h)`.
 */
export interface SmallRecSym<N extends number = number> extends FnSym<N> {
  readonly largeElim: false;
}

/** Recursor handle parameterized by arity and `largeElim` flag. */
export type RecSym<Arity extends number = number, Large extends boolean = boolean> = boolean extends Large
  ? LargeRecSym<Arity> | SmallRecSym<Arity>
  : Large extends true
    ? LargeRecSym<Arity>
    : SmallRecSym<Arity>;

/** Any named declaration or recursor handle accepted by `env.get`, `env.has`, and `env.typeOf`. */
export type NamedSym = AnySym | LargeRecRef;

/** A declaration name string or any handle carrying `.name`. */
export type DeclRef = string | { readonly name: string };

/** Any plain-data `Term` or symbol handle (`ConstSym`, `FnSym<N>`, `SmallRecSym<N>`, `VarSym`). */
export type TermInput = Term | AnySym;

/** Type guard for callable symbol handles (`FnSym`, `SmallRecSym`, `VarSym`). */
export function isSym(value: unknown): value is SymRef {
  return typeof value === "function" && (value as { kind?: unknown }).kind === "sym" && "term" in value;
}

/** Extracts the pure JSON-serialisable AST `Term` from a `TermInput`. */
export function toTerm(input: TermInput): Term {
  if (input.kind === "sym" || (input.kind === "const" && "term" in input)) {
    return (input as SymRef | ConstSym).term;
  }
  return input;
}

function assertNonNegInt(level: number, what: string): void {
  if (!Number.isInteger(level) || level < 0) throw new Error(`invalid ${what} ${level}`);
}

/** Creates a 0-ary `ConstSym` handle (`{ kind: "const", name, levels, arity: 0, term }`). */
export function constSym(name: string, ...levels: number[]): ConstSym {
  levels.forEach((l) => assertNonNegInt(l, "universe level"));
  const term: Const = { kind: "const", name, levels };
  return { kind: "const", name, levels, arity: 0, term };
}

/** Creates an arity-checked callable `FnSym<N>` handle (`N >= 1`). */
export function fnSym<N extends number>(name: string, arity: N, ...levels: number[]): FnSym<N> {
  if (!Number.isInteger(arity) || arity < 1) {
    throw new RangeError(`fnSym "${name}" requires integer arity >= 1, got ${arity}`);
  }
  levels.forEach((l) => assertNonNegInt(l, "universe level"));
  const term: Const = { kind: "const", name, levels };
  const fn = (...args: TermInput[]): Term => {
    if (args.length !== arity) {
      throw new TypeError(`"${name}" expects ${arity} argument${arity === 1 ? "" : "s"}, got ${args.length}`);
    }
    return app(term, ...args);
  };
  Object.defineProperty(fn, "name", { value: name, configurable: true });
  return Object.assign(fn, { kind: "sym" as const, arity, term }) as unknown as FnSym<N>;
}

/** Creates a typed symbol handle of compile-time `arity` (`0` -> `ConstSym`, `N >= 1` -> `FnSym<N>`). */
export function sym<N extends number>(name: string, arity: N, ...levels: number[]): Sym<N> {
  if (!Number.isInteger(arity) || arity < 0) {
    throw new RangeError(`sym "${name}" requires non-negative integer arity, got ${arity}`);
  }
  if (arity === 0) return constSym(name, ...levels) as Sym<N>;
  return fnSym(name, arity, ...levels) as Sym<N>;
}

/** Creates a variadic callable `VarSym` handle. */
export function varSym(name: string, ...levels: number[]): VarSym {
  levels.forEach((l) => assertNonNegInt(l, "universe level"));
  const term: Const = { kind: "const", name, levels };
  const fn = (...args: TermInput[]): Term => app(term, ...args);
  Object.defineProperty(fn, "name", { value: name, configurable: true });
  return Object.assign(fn, { kind: "sym" as const, term }) as VarSym;
}

/** Creates a universe-indexed `LargeRecSym<N>` handle (`I.rec(level)(...args)`). */
export function largeRecSym<N extends number>(name: string, arity: N): LargeRecSym<N> {
  if (!Number.isInteger(arity) || arity < 1) {
    throw new RangeError(`largeRecSym "${name}" requires integer arity >= 1, got ${arity}`);
  }
  const cache = new Map<number, FnSym<N>>();
  const selectLevel = (level: number): FnSym<N> => {
    if (typeof level !== "number" || !Number.isInteger(level) || level < 0) {
      throw new TypeError(`"${name}" expects a non-negative integer universe level, got ${String(level)}`);
    }
    let handle = cache.get(level);
    if (!handle) {
      handle = fnSym(name, arity, level);
      cache.set(level, handle);
    }
    return handle;
  };
  Object.defineProperty(selectLevel, "name", { value: name, configurable: true });
  return Object.assign(selectLevel, {
    kind: "rec_sym" as const,
    arity,
    largeElim: true as const,
    at(level: number): Const {
      return selectLevel(level).term;
    },
  }) as LargeRecSym<N>;
}

/** Creates a Prop-only `SmallRecSym<N>` handle (`I.rec(...args)` with no universe level). */
export function smallRecSym<N extends number>(name: string, arity: N): SmallRecSym<N> {
  const base = fnSym(name, arity);
  return Object.assign(base, { largeElim: false as const }) as SmallRecSym<N>;
}

// ── Universe & core term constructors ───────────────────────────────────────

/** `Sort level`. Prefer `Prop`, `Type` and `typeN` for readability. */
export function sort<L extends number>(level: L): Sort<L> {
  assertNonNegInt(level, "universe level");
  return { kind: "sort", level };
}

/** The universe of propositions, `Sort 0`. */
export const Prop: Sort<0> = { kind: "sort", level: 0 };
/** The universe of ordinary types, `Sort 1`. */
export const Type: Sort<1> = { kind: "sort", level: 1 };
/** `Type n`, which is `Sort (n + 1)`. */
export const typeN = (n: number): Sort<number> => {
  assertNonNegInt(n, "universe level");
  return { kind: "sort", level: n + 1 };
};

/** A raw `Const` reference to a declaration. Recursors with large elimination take the motive's universe: `constant("Nat.rec", 0)`. */
export function constant(name: string, ...levels: number[]): Const {
  return { kind: "const", name, levels };
}

/** A free variable, typed by a `Context` entry of the same name. */
export function fvar(name: string): FVar {
  return { kind: "fvar", name };
}

/** Left-nested application: `app(f, a, b)` is `(f a) b`. */
export function app(fn: TermInput, ...args: TermInput[]): Term {
  return args.reduce<Term>((acc, arg) => ({ kind: "app", fn: acc, arg: toTerm(arg) }), toTerm(fn));
}

let binderCounter = 0;

/** Runs a body callback against a fresh free variable, then binds that variable as `bvar 0`. */
function bind(name: string, body: (x: FVar) => TermInput): Term {
  // The leading control character keeps placeholder names disjoint from user-written free variables.
  const placeholder = `\u0001${name}#${binderCounter++}`;
  return abstract(toTerm(body(fvar(placeholder))), placeholder);
}

/** `fun (name : type) => body(x)`. The callback receives the bound variable as an `FVar`. */
export function lam(name: string, type: TermInput, body: (x: FVar) => TermInput): Lam {
  return { kind: "lam", name, type: toTerm(type), body: bind(name, body) };
}

/** `∀ name : type, body(x)`, the single-binder dependent function type. */
export function pi(name: string, type: TermInput, body: (x: FVar) => TermInput): Pi {
  return { kind: "pi", name, type: toTerm(type), body: bind(name, body) };
}

/** The non-dependent function type, right-nested: `arrow(a, b, c)` is `a → b → c`. */
export function arrow(first: TermInput, ...rest: TermInput[]): Term {
  const all = [first, ...rest].map(toTerm);
  return all.reduceRight((acc, type) => ({ kind: "pi", name: "_", type, body: acc }));
}

/** `let name : type := value; body(x)`. */
export function letIn(name: string, type: TermInput, value: TermInput, body: (x: FVar) => TermInput): Let {
  return { kind: "let", name, type: toTerm(type), value: toTerm(value), body: bind(name, body) };
}

/** The numeral `n` as `Nat.succ (… Nat.zero)`. */
export function nat(n: number): Term {
  if (!Number.isInteger(n) || n < 0) throw new Error(`${n} is not a natural number`);
  let term: Term = constant("Nat.zero");
  for (let i = 0; i < n; i++) term = app(constant("Nat.succ"), term);
  return term;
}

// ── Multi-binder dependent telescopes (`forall`, `fun`) ─────────────────────

export type DepTerm0 = TermInput | (() => TermInput);
export type DepTerm1 = TermInput | ((x1: FVar) => TermInput);
export type DepTerm2 = TermInput | ((x1: FVar, x2: FVar) => TermInput);
export type DepTerm3 = TermInput | ((x1: FVar, x2: FVar, x3: FVar) => TermInput);
export type DepTerm4 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar) => TermInput);
export type DepTerm5 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar) => TermInput);
export type DepTerm6 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar, x6: FVar) => TermInput);
export type DepTerm7 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar, x6: FVar, x7: FVar) => TermInput);
export type DepTerm8 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar, x6: FVar, x7: FVar, x8: FVar) => TermInput);
export type DepTermN = TermInput | ((...vars: FVar[]) => TermInput);

export type Binder0 = readonly [name: string, type: DepTerm0];
export type Binder1 = readonly [name: string, type: DepTerm1];
export type Binder2 = readonly [name: string, type: DepTerm2];
export type Binder3 = readonly [name: string, type: DepTerm3];
export type Binder4 = readonly [name: string, type: DepTerm4];
export type Binder5 = readonly [name: string, type: DepTerm5];
export type Binder6 = readonly [name: string, type: DepTerm6];
export type Binder7 = readonly [name: string, type: DepTerm7];
export type BinderEntry = readonly [name: string, type: DepTermN];

export type Binders1 = readonly [Binder0];
export type Binders2 = readonly [Binder0, Binder1];
export type Binders3 = readonly [Binder0, Binder1, Binder2];
export type Binders4 = readonly [Binder0, Binder1, Binder2, Binder3];
export type Binders5 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4];
export type Binders6 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5];
export type Binders7 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5, Binder6];
export type Binders8 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5, Binder6, Binder7];
export type BindersMany = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5, Binder6, Binder7, BinderEntry, ...BinderEntry[]];

/** Opened telescope entry pairing a user-facing binder hint with its unique placeholder `FVar`. */
export interface OpenedBinder {
  readonly hint: string;
  readonly placeholder: string;
  readonly type: Term;
  readonly fvar: FVar;
}

/** Evaluates a fixed `TermInput` or dependent callback `(...vars) => TermInput` into a `Term`. */
export function resolveDepTerm(spec: DepTermN, vars: readonly FVar[]): Term {
  if (typeof spec === "function" && !isSym(spec)) {
    return toTerm((spec as (...args: FVar[]) => TermInput)(...vars));
  }
  return toTerm(spec as TermInput);
}

/** Opens a dependent binder list sequentially, passing earlier `FVar`s into later domain callbacks. */
export function openBinders(binders: readonly BinderEntry[], outerVars: readonly FVar[] = []): OpenedBinder[] {
  const opened: OpenedBinder[] = [];
  const vars: FVar[] = [...outerVars];
  for (const [hint, typeSpec] of binders) {
    const type = resolveDepTerm(typeSpec, vars);
    const placeholder = `\u0001${hint}#${binderCounter++}`;
    const v = fvar(placeholder);
    opened.push({ hint, placeholder, type, fvar: v });
    vars.push(v);
  }
  return opened;
}

/** Closes `body` under `opened` binders from innermost to outermost as `pi` or `lam`. */
export function closeBinders(kind: "pi" | "lam", binders: readonly OpenedBinder[], body: Term): Term {
  return binders.reduceRight<Term>(
    (acc, b) => ({ kind, name: b.hint, type: b.type, body: abstract(acc, b.placeholder) }),
    body,
  );
}

/**
 * Multi-binder dependent function type `∀ (x₁ : A₁) (x₂ : A₂ x₁) …, B x₁ x₂ …`.
 * Later binder types and the body receive all preceding bound variables as `FVar`s.
 */
export function forall(binders: Binders1, body: DepTerm1): Pi;
export function forall(binders: Binders2, body: DepTerm2): Pi;
export function forall(binders: Binders3, body: DepTerm3): Pi;
export function forall(binders: Binders4, body: DepTerm4): Pi;
export function forall(binders: Binders5, body: DepTerm5): Pi;
export function forall(binders: Binders6, body: DepTerm6): Pi;
export function forall(binders: Binders7, body: DepTerm7): Pi;
export function forall(binders: Binders8, body: DepTerm8): Pi;
export function forall(binders: readonly [BinderEntry, ...BinderEntry[]], body: DepTermN): Pi;
export function forall(binders: readonly BinderEntry[], body: DepTermN): Pi {
  if (binders.length === 0) throw new RangeError("forall requires at least one binder");
  const opened = openBinders(binders);
  const bodyTerm = resolveDepTerm(body, opened.map((b) => b.fvar));
  return closeBinders("pi", opened, bodyTerm) as Pi;
}

/**
 * Multi-binder dependent lambda `fun (x₁ : A₁) (x₂ : A₂ x₁) … => body(x₁, x₂, …)`.
 * Later binder types and the body receive all preceding bound variables as `FVar`s.
 */
export function fun(binders: Binders1, body: DepTerm1): Lam;
export function fun(binders: Binders2, body: DepTerm2): Lam;
export function fun(binders: Binders3, body: DepTerm3): Lam;
export function fun(binders: Binders4, body: DepTerm4): Lam;
export function fun(binders: Binders5, body: DepTerm5): Lam;
export function fun(binders: Binders6, body: DepTerm6): Lam;
export function fun(binders: Binders7, body: DepTerm7): Lam;
export function fun(binders: Binders8, body: DepTerm8): Lam;
export function fun(binders: readonly [BinderEntry, ...BinderEntry[]], body: DepTermN): Lam;
export function fun(binders: readonly BinderEntry[], body: DepTermN): Lam {
  if (binders.length === 0) throw new RangeError("fun requires at least one binder");
  const opened = openBinders(binders);
  const bodyTerm = resolveDepTerm(body, opened.map((b) => b.fvar));
  return closeBinders("lam", opened, bodyTerm) as Lam;
}

/** Typed constructor specification returned by `ctor(fields, result?)` for `env.inductive`. */
export interface CtorSpec<NumFields extends number = number> {
  readonly kind: "ctor_spec";
  readonly arity: NumFields;
  readonly fields: readonly BinderEntry[];
  readonly result?: DepTermN;
}

/**
 * Builds a typed constructor specification for `env.inductive`, inferring dependent field
 * variables `(x1, x2, ...)` as `FVar`s and preserving the exact field count `NumFields` at compile time.
 */
export function ctor(fields: readonly [], result?: DepTerm0): CtorSpec<0>;
export function ctor(fields: Binders1, result?: DepTerm1): CtorSpec<1>;
export function ctor(fields: Binders2, result?: DepTerm2): CtorSpec<2>;
export function ctor(fields: Binders3, result?: DepTerm3): CtorSpec<3>;
export function ctor(fields: Binders4, result?: DepTerm4): CtorSpec<4>;
export function ctor(fields: Binders5, result?: DepTerm5): CtorSpec<5>;
export function ctor(fields: Binders6, result?: DepTerm6): CtorSpec<6>;
export function ctor(fields: Binders7, result?: DepTerm7): CtorSpec<7>;
export function ctor(fields: Binders8, result?: DepTerm8): CtorSpec<8>;
export function ctor(fields: readonly BinderEntry[], result?: DepTermN): CtorSpec<number> {
  return { kind: "ctor_spec", arity: fields.length, fields, result };
}

// ── Logical & equality notation builders ────────────────────────────────────

const EXISTS_CONST = constant("Exists");
const NOT_CONST = constant("Not");
const AND_CONST = constant("And");
const OR_CONST = constant("Or");
const IFF_CONST = constant("Iff");
const EQ_CONST = constant("Eq");

/**
 * Existential quantification `∃ x : domain, body(x)` (`Exists domain (fun x : domain => body(x))`),
 * with both single-binder and multi-binder telescope overloads.
 */
export function exists(name: string, domain: TermInput, body: (x: FVar) => TermInput): Term;
export function exists(binders: Binders1, body: DepTerm1): Term;
export function exists(binders: Binders2, body: DepTerm2): Term;
export function exists(binders: Binders3, body: DepTerm3): Term;
export function exists(binders: Binders4, body: DepTerm4): Term;
export function exists(binders: Binders5, body: DepTerm5): Term;
export function exists(binders: Binders6, body: DepTerm6): Term;
export function exists(binders: Binders7, body: DepTerm7): Term;
export function exists(binders: Binders8, body: DepTerm8): Term;
export function exists(binders: readonly [BinderEntry, ...BinderEntry[]], body: DepTermN): Term;
export function exists(
  nameOrBinders: string | readonly BinderEntry[],
  domainOrBody: TermInput | DepTermN,
  maybeBody?: (x: FVar) => TermInput,
): Term {
  if (typeof nameOrBinders === "string") {
    const domain = toTerm(domainOrBody as TermInput);
    return app(EXISTS_CONST, domain, lam(nameOrBinders, domain, maybeBody!));
  }
  if (nameOrBinders.length === 0) throw new RangeError("exists requires at least one binder");
  const opened = openBinders(nameOrBinders);
  const bodyTerm = resolveDepTerm(domainOrBody as DepTermN, opened.map((b) => b.fvar));
  return opened.reduceRight<Term>(
    (acc, b) => app(EXISTS_CONST, b.type, { kind: "lam", name: b.hint, type: b.type, body: abstract(acc, b.placeholder) }),
    bodyTerm,
  );
}

/** Logical negation `¬p` (`Not p`). */
export function not(p: TermInput): Term {
  return app(NOT_CONST, p);
}

/** Conjunction `p ∧ q` (`And p q`). Right-nests when given 3 or more arguments. */
export function and(p: TermInput, q: TermInput, ...rest: TermInput[]): Term {
  const all = [p, q, ...rest].map(toTerm);
  return all.reduceRight((acc, left) => app(AND_CONST, left, acc));
}

/** Disjunction `p ∨ q` (`Or p q`). Right-nests when given 3 or more arguments. */
export function or(p: TermInput, q: TermInput, ...rest: TermInput[]): Term {
  const all = [p, q, ...rest].map(toTerm);
  return all.reduceRight((acc, left) => app(OR_CONST, left, acc));
}

/** Bi-implication `p ↔ q` (`Iff p q`). */
export function iff(p: TermInput, q: TermInput): Term {
  return app(IFF_CONST, p, q);
}

/** Propositional equality `Eq α a b`. */
export function eq(alpha: TermInput, a: TermInput, b: TermInput): Term {
  return app(EQ_CONST, alpha, a, b);
}

/** Propositional disequality `¬(Eq α a b)` (`Not (Eq α a b)`). */
export function neq(alpha: TermInput, a: TermInput, b: TermInput): Term {
  return not(eq(alpha, a, b));
}

// ── Binding operations ──────────────────────────────────────────────────────

/**
 * Opens a binder: replaces `bvar 0` of `body` with `value`.
 * `value` must have no loose bound variables, which holds for anything the kernel passes.
 */
export function instantiate(body: TermInput, value: TermInput): Term {
  const valTerm = toTerm(value);
  const go = (t: Term, depth: number): Term => {
    switch (t.kind) {
      case "bvar":
        if (t.index === depth) return valTerm;
        return t.index > depth ? { kind: "bvar", index: t.index - 1 } : t;
      case "sort":
      case "fvar":
      case "const":
        return t;
      case "app": {
        const fn = go(t.fn, depth);
        const arg = go(t.arg, depth);
        return fn === t.fn && arg === t.arg ? t : { kind: "app", fn, arg };
      }
      case "lam":
      case "pi": {
        const type = go(t.type, depth);
        const inner = go(t.body, depth + 1);
        return type === t.type && inner === t.body ? t : { kind: t.kind, name: t.name, type, body: inner };
      }
      case "let": {
        const type = go(t.type, depth);
        const val = go(t.value, depth);
        const inner = go(t.body, depth + 1);
        return type === t.type && val === t.value && inner === t.body
          ? t
          : { kind: "let", name: t.name, type, value: val, body: inner };
      }
    }
  };
  return go(toTerm(body), 0);
}

/** Closes a binder: replaces the free variable `name` with `bvar 0`, ready to sit under a binder. */
export function abstract(term: TermInput, name: string): Term {
  const go = (t: Term, depth: number): Term => {
    switch (t.kind) {
      case "fvar":
        return t.name === name ? { kind: "bvar", index: depth } : t;
      case "sort":
      case "bvar":
      case "const":
        return t;
      case "app": {
        const fn = go(t.fn, depth);
        const arg = go(t.arg, depth);
        return fn === t.fn && arg === t.arg ? t : { kind: "app", fn, arg };
      }
      case "lam":
      case "pi": {
        const type = go(t.type, depth);
        const inner = go(t.body, depth + 1);
        return type === t.type && inner === t.body ? t : { kind: t.kind, name: t.name, type, body: inner };
      }
      case "let": {
        const type = go(t.type, depth);
        const val = go(t.value, depth);
        const inner = go(t.body, depth + 1);
        return type === t.type && val === t.value && inner === t.body
          ? t
          : { kind: "let", name: t.name, type, value: val, body: inner };
      }
    }
  };
  return go(toTerm(term), 0);
}

/** `∀ locals, body`: binds each local in turn, innermost last. Later local types may mention earlier locals. */
export function piOver(locals: readonly Local[], body: TermInput): Term {
  return locals.reduceRight<Term>(
    (acc, local) => ({ kind: "pi", name: local.name, type: toTerm(local.type), body: abstract(acc, local.name) }),
    toTerm(body),
  );
}

/** `fun locals => body`, the lambda counterpart of `piOver`. */
export function lamOver(locals: readonly Local[], body: TermInput): Term {
  return locals.reduceRight<Term>(
    (acc, local) => ({ kind: "lam", name: local.name, type: toTerm(local.type), body: abstract(acc, local.name) }),
    toTerm(body),
  );
}

// ── Inspection ──────────────────────────────────────────────────────────────

/** Splits `f a b c` into the head `f` and the arguments `[a, b, c]`. */
export function spine(term: TermInput): [head: Term, args: Term[]] {
  const args: Term[] = [];
  let head = toTerm(term);
  while (head.kind === "app") {
    args.push(head.arg);
    head = head.fn;
  }
  return [head, args.reverse()];
}

function equalsTerm(a: Term, b: Term): boolean {
  if (a === b) return true;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "sort":
      return a.level === (b as Sort).level;
    case "bvar":
      return a.index === (b as typeof a).index;
    case "fvar":
      return a.name === (b as FVar).name;
    case "const": {
      const other = b as Const;
      return (
        a.name === other.name &&
        a.levels.length === other.levels.length &&
        a.levels.every((level, i) => level === other.levels[i])
      );
    }
    case "app": {
      const other = b as App;
      return equalsTerm(a.fn, other.fn) && equalsTerm(a.arg, other.arg);
    }
    case "lam":
    case "pi": {
      const other = b as Lam | Pi;
      return equalsTerm(a.type, other.type) && equalsTerm(a.body, other.body);
    }
    case "let": {
      const other = b as Let;
      return equalsTerm(a.type, other.type) && equalsTerm(a.value, other.value) && equalsTerm(a.body, other.body);
    }
  }
}

/** Structural equality that ignores binder names, so it is equality up to renaming of bound variables. */
export function equals(a: TermInput, b: TermInput): boolean {
  return equalsTerm(toTerm(a), toTerm(b));
}

function hasLooseBVarTerm(term: Term, index: number): boolean {
  switch (term.kind) {
    case "bvar":
      return term.index === index;
    case "sort":
    case "fvar":
    case "const":
      return false;
    case "app":
      return hasLooseBVarTerm(term.fn, index) || hasLooseBVarTerm(term.arg, index);
    case "lam":
    case "pi":
      return hasLooseBVarTerm(term.type, index) || hasLooseBVarTerm(term.body, index + 1);
    case "let":
      return hasLooseBVarTerm(term.type, index) || hasLooseBVarTerm(term.value, index) || hasLooseBVarTerm(term.body, index + 1);
  }
}

/** True if `bvar index`, counted from outside `term`, occurs in it. `hasLooseBVar(body, 0)` asks whether a binder is used. */
export function hasLooseBVar(term: TermInput, index = 0): boolean {
  return hasLooseBVarTerm(toTerm(term), index);
}

/** True if no bound variable points outside the term. */
export function isClosed(term: TermInput): boolean {
  const go = (t: Term, depth: number): boolean => {
    switch (t.kind) {
      case "bvar":
        return t.index < depth;
      case "sort":
      case "fvar":
      case "const":
        return true;
      case "app":
        return go(t.fn, depth) && go(t.arg, depth);
      case "lam":
      case "pi":
        return go(t.type, depth) && go(t.body, depth + 1);
      case "let":
        return go(t.type, depth) && go(t.value, depth) && go(t.body, depth + 1);
    }
  };
  return go(toTerm(term), 0);
}

function collect(term: Term, kind: "fvar" | "const", out: Set<string>): Set<string> {
  switch (term.kind) {
    case "fvar":
    case "const":
      if (term.kind === kind) out.add(term.name);
      return out;
    case "sort":
    case "bvar":
      return out;
    case "app":
      collect(term.fn, kind, out);
      return collect(term.arg, kind, out);
    case "lam":
    case "pi":
      collect(term.type, kind, out);
      return collect(term.body, kind, out);
    case "let":
      collect(term.type, kind, out);
      collect(term.value, kind, out);
      return collect(term.body, kind, out);
  }
}

/** The names of the free variables in a term, in first-occurrence order. */
export function freeVars(term: TermInput): Set<string> {
  return collect(toTerm(term), "fvar", new Set());
}

/** The names of the declarations a term refers to, in first-occurrence order. */
export function constants(term: TermInput): Set<string> {
  return collect(toTerm(term), "const", new Set());
}

/** Returns a name based on `hint` that is not in `taken`: `x`, then `x_1`, `x_2`, … */
export function freshName(hint: string, taken: (name: string) => boolean): string {
  const base = hint === "" || hint === "_" ? "a" : hint;
  if (!taken(base)) return base;
  const root = base.replace(/_[0-9]+$/, "");
  for (let i = 1; ; i++) {
    const candidate = `${root}_${i}`;
    if (!taken(candidate)) return candidate;
  }
}

/**
 * Builders and operations for dependently typed terms in locally nameless form: bound variables
 * are de Bruijn indices (`bvar`), free variables are named (`fvar`).
 *
 * Covers typed symbol and recursor handles that can be applied like functions, core constructors
 * (`sort`, `app`, `lam`, `pi`, `letIn`, ...), multi-binder telescopes (`forall`, `fun`, `exists`,
 * `ctor`), logical notation (`and`, `or`, `eq`, ...), binder opening and closing (`instantiate`,
 * `abstract`), and structural inspection (`spine`, `equals`, `freeVars`, ...).
 *
 * Binder builders take callbacks: the body is built against a fresh placeholder `FVar` whose name
 * starts with a control character and ends in a counter, then that variable is abstracted back to a `bvar`.
 */
import type { App, BVar, Const, FVar, Lam, Let, Local, Pi, Sort, Term } from "./types.js";

/** Raised when a term is malformed, ill-typed, exceeds kernel limits, or a declaration is rejected. */
export class TypeCheckError extends Error {
  /** The declaration being checked when the error occurred, if any. */
  declaration?: string;

  constructor(message: string) {
    super(message);
    this.name = "TypeCheckError";
  }
}

/** Maximum universe level of any `Sort` term (`sort(MAX_UNIVERSE_LEVEL - 1)` has type `sort(MAX_UNIVERSE_LEVEL)`). */
export const MAX_UNIVERSE_LEVEL = 1_000_000;

const MAX_HANDLE_LEVEL_CACHE = 64;

/** Private registry of authentic symbol handles (`ConstSym`, `FnSym`, `SmallRecSym`, `VarSym`). */
const handleTerms = new WeakMap<object, Const>();

/** Fast-path set of already validated and deep-frozen canonical `Term` nodes. */
const canonicalTerms = new WeakSet<Term>();

/** Minimum number of enclosing binders required to close all `bvar`s in a canonical `Term` (`0` iff closed). */
const boundDepth = new WeakMap<Term, number>();

function computeBoundDepth(term: Term): number {
  switch (term.kind) {
    case "sort":
    case "fvar":
    case "const":
      return 0;
    case "bvar":
      return term.index + 1;
    case "app":
      return Math.max(boundDepth.get(term.fn) ?? 0, boundDepth.get(term.arg) ?? 0);
    case "lam":
    case "pi":
      return Math.max(boundDepth.get(term.type) ?? 0, Math.max(0, (boundDepth.get(term.body) ?? 0) - 1));
    case "let":
      return Math.max(
        boundDepth.get(term.type) ?? 0,
        boundDepth.get(term.value) ?? 0,
        Math.max(0, (boundDepth.get(term.body) ?? 0) - 1),
      );
  }
}

function markCanonical<T extends Term>(term: T): T {
  boundDepth.set(term, computeBoundDepth(term));
  Object.freeze(term);
  canonicalTerms.add(term);
  return term;
}

export function assertUniverseLevel(level: number): void {
  if (typeof level !== "number" || !Number.isSafeInteger(level) || level < 0 || level > MAX_UNIVERSE_LEVEL) {
    throw new TypeCheckError(`invalid universe level ${String(level)}`);
  }
}

function assertNonNegInt(level: number, what: string): void {
  if (what === "universe level") {
    assertUniverseLevel(level);
    return;
  }
  if (typeof level !== "number" || !Number.isSafeInteger(level) || level < 0) {
    throw new TypeCheckError(`invalid ${what} ${String(level)}`);
  }
}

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

/** Type guard for genuine callable symbol handles (`FnSym`, `SmallRecSym`, `VarSym`). */
export function isSym(value: unknown): value is SymRef {
  return typeof value === "function" && handleTerms.has(value);
}

/** True if `value` is a genuine symbol handle (`ConstSym` or callable `SymRef`). */
export function isHandle(value: unknown): value is AnySym {
  return (typeof value === "object" || typeof value === "function") && value !== null && handleTerms.has(value);
}

/**
 * Validates, unwraps genuine symbol handles, strips extraneous properties, and deep-freezes
 * a `TermInput` into a canonical `Term` AST. Already-canonical terms return in O(1) by identity.
 */
export function toTerm(input: TermInput): Term {
  if ((typeof input !== "object" && typeof input !== "function") || input === null) {
    throw new TypeCheckError("expected a term object");
  }
  const directHandle = handleTerms.get(input);
  if (directHandle !== undefined) return directHandle;
  if (typeof input === "function") {
    throw new TypeCheckError("unapplied recursor or function is not a term; supply its universe level or arguments");
  }
  if (canonicalTerms.has(input as Term)) return input as Term;
  return canonicalizeTree(input);
}

function canonicalizeTree(root: unknown): Term {
  type Frame =
    | { stage: 0; node: unknown }
    | { stage: 1; kind: "app"; raw: App }
    | { stage: 1; kind: "lam" | "pi"; name: string; raw: Lam | Pi }
    | { stage: 1; kind: "let"; name: string; raw: Let };

  const work: Frame[] = [{ stage: 0, node: root }];
  const results: Term[] = [];
  const active = new Set<object>();

  while (work.length > 0) {
    const frame = work.pop()!;
    if (frame.stage === 1) {
      active.delete(frame.raw);
      if (frame.kind === "app") {
        const arg = results.pop()!;
        const fn = results.pop()!;
        results.push(markCanonical({ kind: "app", fn, arg }));
      } else if (frame.kind === "lam" || frame.kind === "pi") {
        const body = results.pop()!;
        const type = results.pop()!;
        results.push(markCanonical({ kind: frame.kind, name: frame.name, type, body }));
      } else {
        const body = results.pop()!;
        const value = results.pop()!;
        const type = results.pop()!;
        results.push(markCanonical({ kind: "let", name: frame.name, type, value, body }));
      }
      continue;
    }

    const raw = frame.node;
    if ((typeof raw !== "object" && typeof raw !== "function") || raw === null) {
      throw new TypeCheckError("expected a term object");
    }
    const branded = handleTerms.get(raw);
    if (branded !== undefined) {
      results.push(branded);
      continue;
    }
    if (typeof raw === "function") {
      throw new TypeCheckError("unapplied recursor or function is not a term");
    }
    if (canonicalTerms.has(raw as Term)) {
      results.push(raw as Term);
      continue;
    }
    if (active.has(raw)) {
      throw new TypeCheckError("cyclic term object is not allowed");
    }

    const rec = raw as Record<string, unknown>;
    switch (rec.kind) {
      case "sort": {
        const level = rec.level;
        if (typeof level !== "number") throw new TypeCheckError(`invalid universe level ${String(level)}`);
        assertUniverseLevel(level);
        results.push(markCanonical({ kind: "sort", level: level === 0 ? 0 : level }));
        break;
      }
      case "bvar": {
        const index = rec.index;
        if (typeof index !== "number" || !Number.isSafeInteger(index) || index < 0) {
          throw new TypeCheckError(`invalid bound variable index ${String(index)}`);
        }
        results.push(markCanonical({ kind: "bvar", index: index === 0 ? 0 : index }));
        break;
      }
      case "fvar": {
        const name = rec.name;
        if (typeof name !== "string" || name.length === 0) {
          throw new TypeCheckError("free variable name must be a non-empty string");
        }
        results.push(markCanonical({ kind: "fvar", name }));
        break;
      }
      case "const": {
        const name = rec.name;
        const levels = rec.levels;
        if (typeof name !== "string" || name.length === 0) {
          throw new TypeCheckError("constant name must be a non-empty string");
        }
        if (!Array.isArray(levels)) {
          throw new TypeCheckError(`invalid universe levels on constant "${name}"`);
        }
        const cleanLevels: number[] = [];
        for (const l of levels) {
          if (typeof l !== "number") throw new TypeCheckError(`invalid universe level ${String(l)}`);
          assertUniverseLevel(l);
          cleanLevels.push(l === 0 ? 0 : l);
        }
        results.push(markCanonical({ kind: "const", name, levels: Object.freeze(cleanLevels) }));
        break;
      }
      case "app": {
        active.add(raw);
        work.push({ stage: 1, kind: "app", raw: raw as App });
        work.push({ stage: 0, node: rec.arg });
        work.push({ stage: 0, node: rec.fn });
        break;
      }
      case "lam":
      case "pi": {
        const name = rec.name;
        if (typeof name !== "string") {
          throw new TypeCheckError(`${rec.kind} binder name must be a string`);
        }
        active.add(raw);
        work.push({ stage: 1, kind: rec.kind, name, raw: raw as Lam | Pi });
        work.push({ stage: 0, node: rec.body });
        work.push({ stage: 0, node: rec.type });
        break;
      }
      case "let": {
        const name = rec.name;
        if (typeof name !== "string") {
          throw new TypeCheckError("let binder name must be a string");
        }
        active.add(raw);
        work.push({ stage: 1, kind: "let", name, raw: raw as Let });
        work.push({ stage: 0, node: rec.body });
        work.push({ stage: 0, node: rec.value });
        work.push({ stage: 0, node: rec.type });
        break;
      }
      default:
        throw new TypeCheckError(`unknown term kind ${ typeof rec.kind === "string" ? `"${rec.kind}"` : typeof rec.kind }`);
    }
  }

  return results[0]!;
}

/** Creates a 0-ary `ConstSym` handle (`{ kind: "const", name, levels, arity: 0, term }`). */
export function constSym(name: string, ...levels: number[]): ConstSym {
  if (typeof name !== "string" || name.length === 0) {
    throw new TypeError("constant name must be a non-empty string");
  }
  levels.forEach((l) => assertNonNegInt(l, "universe level"));
  const frozenLevels = Object.freeze(levels.map((l) => (l === 0 ? 0 : l)));
  const term: Const = markCanonical({ kind: "const", name, levels: frozenLevels });
  const handle = {} as ConstSym;
  Object.defineProperties(handle, {
    kind: { value: "const", enumerable: true, writable: false, configurable: false },
    name: { value: name, enumerable: true, writable: false, configurable: false },
    levels: { value: frozenLevels, enumerable: true, writable: false, configurable: false },
    arity: { value: 0, enumerable: true, writable: false, configurable: false },
    term: { value: term, enumerable: true, writable: false, configurable: false },
  });
  handleTerms.set(handle, term);
  return handle;
}

/** Creates an arity-checked callable `FnSym<N>` handle (`N >= 1`). */
export function fnSym<N extends number>(name: string, arity: N, ...levels: number[]): FnSym<N> {
  if (typeof name !== "string" || name.length === 0) {
    throw new TypeError("symbol name must be a non-empty string");
  }
  if (!Number.isSafeInteger(arity) || arity < 1) {
    throw new RangeError(`fnSym "${name}" requires integer arity >= 1, got ${arity}`);
  }
  levels.forEach((l) => assertNonNegInt(l, "universe level"));
  const frozenLevels = Object.freeze(levels.map((l) => (l === 0 ? 0 : l)));
  const term: Const = markCanonical({ kind: "const", name, levels: frozenLevels });
  const fn = (...args: TermInput[]): Term => {
    if (args.length !== arity) {
      throw new TypeError(`"${name}" expects ${arity} argument${arity === 1 ? "" : "s"}, got ${args.length}`);
    }
    return app(term, ...args);
  };
  Object.defineProperties(fn, {
    name: { value: name, enumerable: false, writable: false, configurable: false },
    kind: { value: "sym", enumerable: true, writable: false, configurable: false },
    arity: { value: arity, enumerable: true, writable: false, configurable: false },
    term: { value: term, enumerable: true, writable: false, configurable: false },
  });
  const handle = fn as unknown as FnSym<N>;
  handleTerms.set(handle, term);
  return handle;
}

/** Creates a typed symbol handle of compile-time `arity` (`0` -> `ConstSym`, `N >= 1` -> `FnSym<N>`). */
export function sym<N extends number>(name: string, arity: N, ...levels: number[]): Sym<N> {
  if (!Number.isSafeInteger(arity) || arity < 0) {
    throw new RangeError(`sym "${name}" requires non-negative integer arity, got ${arity}`);
  }
  if (arity === 0) return constSym(name, ...levels) as Sym<N>;
  return fnSym(name, arity, ...levels) as Sym<N>;
}

/** Creates a variadic callable `VarSym` handle. */
export function varSym(name: string, ...levels: number[]): VarSym {
  if (typeof name !== "string" || name.length === 0) {
    throw new TypeError("symbol name must be a non-empty string");
  }
  levels.forEach((l) => assertNonNegInt(l, "universe level"));
  const frozenLevels = Object.freeze(levels.map((l) => (l === 0 ? 0 : l)));
  const term: Const = markCanonical({ kind: "const", name, levels: frozenLevels });
  const fn = (...args: TermInput[]): Term => app(term, ...args);
  Object.defineProperty(fn, "name", { value: name, configurable: true });
  const handle = Object.assign(fn, { kind: "sym" as const, term }) as VarSym;
  handleTerms.set(handle, term);
  return handle;
}

/** Creates a universe-indexed `LargeRecSym<N>` handle (`I.rec(level)(...args)`). */
export function largeRecSym<N extends number>(name: string, arity: N): LargeRecSym<N> {
  if (typeof name !== "string" || name.length === 0) {
    throw new TypeError("recursor name must be a non-empty string");
  }
  if (!Number.isSafeInteger(arity) || arity < 1) {
    throw new RangeError(`largeRecSym "${name}" requires integer arity >= 1, got ${arity}`);
  }
  const cache = new Map<number, FnSym<N>>();
  const selectLevel = (level: number): FnSym<N> => {
    if (typeof level !== "number" || !Number.isSafeInteger(level) || level < 0 || level > MAX_UNIVERSE_LEVEL) {
      throw new TypeError(`"${name}" expects a non-negative integer universe level, got ${String(level)}`);
    }
    const normLevel = level === 0 ? 0 : level;
    let handle = cache.get(normLevel);
    if (!handle) {
      if (cache.size >= MAX_HANDLE_LEVEL_CACHE) {
        const oldest = cache.keys().next().value;
        if (oldest !== undefined) cache.delete(oldest);
      }
      handle = fnSym(name, arity, normLevel);
      cache.set(normLevel, handle);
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
  assertUniverseLevel(level);
  const norm = (level === 0 ? 0 : level) as L;
  return markCanonical({ kind: "sort", level: norm });
}

/** The universe of propositions, `Sort 0`. */
export const Prop: Sort<0> = markCanonical({ kind: "sort", level: 0 });
/** The universe of ordinary types, `Sort 1`. */
export const Type: Sort<1> = markCanonical({ kind: "sort", level: 1 });
/** `Type n`, which is `Sort (n + 1)`. */
export const typeN = (n: number): Sort<number> => {
  if (typeof n !== "number" || !Number.isSafeInteger(n) || n < 0 || n >= MAX_UNIVERSE_LEVEL) {
    throw new TypeCheckError(`invalid universe level ${String(n)}`);
  }
  return markCanonical({ kind: "sort", level: n + 1 });
};

/** A raw `Const` reference to a declaration. Recursors with large elimination take the motive's universe: `constant("Nat.rec", 0)`. */
export function constant(name: string, ...levels: number[]): Const {
  if (typeof name !== "string" || name.length === 0) {
    throw new TypeCheckError("constant name must be a non-empty string");
  }
  levels.forEach(assertUniverseLevel);
  return markCanonical({
    kind: "const",
    name,
    levels: Object.freeze(levels.map((l) => (l === 0 ? 0 : l))),
  });
}

/** A free variable, typed by a `Context` entry of the same name. */
export function fvar(name: string): FVar {
  if (typeof name !== "string" || name.length === 0) {
    throw new TypeCheckError("free variable name must be a non-empty string");
  }
  return markCanonical({ kind: "fvar", name });
}

/** Left-nested application: `app(f, a, b)` is `(f a) b`. */
export function app(fn: TermInput, ...args: TermInput[]): Term {
  return args.reduce<Term>(
    (acc, arg) => markCanonical({ kind: "app", fn: acc, arg: toTerm(arg) }),
    toTerm(fn),
  );
}

let binderCounter = 0;

/** Runs a body callback against a fresh free variable, then binds that variable as `bvar 0`. */
function bind(name: string, body: (x: FVar) => TermInput): Term {
  const placeholder = `\u0001${name}#${binderCounter++}`;
  return abstract(toTerm(body(fvar(placeholder))), placeholder);
}

/** `fun (name : type) => body(x)`. The callback receives the bound variable as an `FVar`. */
export function lam(name: string, type: TermInput, body: (x: FVar) => TermInput): Lam {
  if (typeof name !== "string") throw new TypeCheckError("lam binder name must be a string");
  return markCanonical({ kind: "lam", name, type: toTerm(type), body: bind(name, body) });
}

/** `∀ name : type, body(x)`, the single-binder dependent function type. */
export function pi(name: string, type: TermInput, body: (x: FVar) => TermInput): Pi {
  if (typeof name !== "string") throw new TypeCheckError("pi binder name must be a string");
  return markCanonical({ kind: "pi", name, type: toTerm(type), body: bind(name, body) });
}

function shiftLooseBVars(term: Term, delta: number, cutoff = 0, onVisit?: () => void): Term {
  if (delta === 0 || isClosedFrom(term, cutoff)) return term;
  type Frame =
    | { stage: 0; node: Term; depth: number }
    | { stage: 1; orig: App | Lam | Pi | Let };

  const work: Frame[] = [{ stage: 0, node: term, depth: cutoff }];
  const out: Term[] = [];
  while (work.length > 0) {
    const f = work.pop()!;
    if (f.stage === 1) {
      const orig = f.orig;
      if (orig.kind === "app") {
        const arg = out.pop()!;
        const fn = out.pop()!;
        out.push(fn === orig.fn && arg === orig.arg ? orig : markCanonical({ kind: "app", fn, arg }));
      } else if (orig.kind === "lam" || orig.kind === "pi") {
        const body = out.pop()!;
        const type = out.pop()!;
        out.push(
          type === orig.type && body === orig.body
            ? orig
            : markCanonical({ kind: orig.kind, name: orig.name, type, body }),
        );
      } else {
        const body = out.pop()!;
        const value = out.pop()!;
        const type = out.pop()!;
        out.push(
          type === orig.type && value === orig.value && body === orig.body
            ? orig
            : markCanonical({ kind: "let", name: orig.name, type, value, body }),
        );
      }
      continue;
    }
    onVisit?.();
    const t = f.node;
    const tBound = boundDepth.get(t);
    if (tBound !== undefined && tBound <= f.depth) {
      out.push(t);
      continue;
    }
    switch (t.kind) {
      case "bvar":
        out.push(t.index >= f.depth ? markCanonical({ kind: "bvar", index: t.index + delta }) : t);
        break;
      case "sort":
      case "fvar":
      case "const":
        out.push(t);
        break;
      case "app":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.arg, depth: f.depth });
        work.push({ stage: 0, node: t.fn, depth: f.depth });
        break;
      case "lam":
      case "pi":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.body, depth: f.depth + 1 });
        work.push({ stage: 0, node: t.type, depth: f.depth });
        break;
      case "let":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.body, depth: f.depth + 1 });
        work.push({ stage: 0, node: t.value, depth: f.depth });
        work.push({ stage: 0, node: t.type, depth: f.depth });
        break;
    }
  }
  return out[0]!;
}

/** The non-dependent function type, right-nested: `arrow(a, b, c)` is `a → b → c`. */
export function arrow(first: TermInput, ...rest: TermInput[]): Term {
  const all = [first, ...rest].map(toTerm);
  return all.reduceRight((acc, type) =>
    markCanonical({ kind: "pi", name: "_", type, body: shiftLooseBVars(acc, 1, 0) }),
  );
}

/** `let name : type := value; body(x)`. */
export function letIn(name: string, type: TermInput, value: TermInput, body: (x: FVar) => TermInput): Let {
  if (typeof name !== "string") throw new TypeCheckError("let binder name must be a string");
  return markCanonical({ kind: "let", name, type: toTerm(type), value: toTerm(value), body: bind(name, body) });
}

/** The numeral `n` as `Nat.succ (… Nat.zero)`. */
export function nat(n: number): Term {
  if (typeof n !== "number" || !Number.isSafeInteger(n) || n < 0) {
    throw new Error(`${n} is not a natural number`);
  }
  const zero = constant("Nat.zero");
  const succ = constant("Nat.succ");
  let term: Term = zero;
  for (let i = 0; i < n; i++) term = app(succ, term);
  return term;
}

// ── Multi-binder dependent telescopes (`forall`, `fun`) ─────────────────────

/**
 * A telescope binder type or body that may depend on earlier bound variables: either a fixed
 * `TermInput`, or a callback that receives those variables as `FVar`s (outermost first).
 * The digit in `DepTerm0` … `DepTerm8` is the callback's parameter count; `DepTermN` takes any number.
 * `resolveDepTerm` treats callable symbol handles as fixed terms, not as callbacks.
 *
 * `DepTerm0` is a fixed term or a zero-argument thunk.
 */
export type DepTerm0 = TermInput | (() => TermInput);
/** A fixed `TermInput`, or a callback over the 1 preceding bound variable. See `DepTerm0`. */
export type DepTerm1 = TermInput | ((x1: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 2 preceding bound variables. See `DepTerm0`. */
export type DepTerm2 = TermInput | ((x1: FVar, x2: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 3 preceding bound variables. See `DepTerm0`. */
export type DepTerm3 = TermInput | ((x1: FVar, x2: FVar, x3: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 4 preceding bound variables. See `DepTerm0`. */
export type DepTerm4 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 5 preceding bound variables. See `DepTerm0`. */
export type DepTerm5 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 6 preceding bound variables. See `DepTerm0`. */
export type DepTerm6 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar, x6: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 7 preceding bound variables. See `DepTerm0`. */
export type DepTerm7 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar, x6: FVar, x7: FVar) => TermInput);
/** A fixed `TermInput`, or a callback over the 8 preceding bound variables. See `DepTerm0`. */
export type DepTerm8 = TermInput | ((x1: FVar, x2: FVar, x3: FVar, x4: FVar, x5: FVar, x6: FVar, x7: FVar, x8: FVar) => TermInput);
/** Arity-erased form: a fixed `TermInput`, or a callback receiving all preceding bound variables as a rest parameter. */
export type DepTermN = TermInput | ((...vars: FVar[]) => TermInput);

/**
 * First binder of a telescope as `[name, type]`; its type callback takes no variables.
 * The name is a display hint: `openBinders` pairs it with a unique placeholder, so repeated names do not clash.
 */
export type Binder0 = readonly [name: string, type: DepTerm0];
/** Second telescope binder `[name, type]`; a type callback receives the 1 earlier bound variable. */
export type Binder1 = readonly [name: string, type: DepTerm1];
/** Third telescope binder `[name, type]`; a type callback receives the 2 earlier bound variables. */
export type Binder2 = readonly [name: string, type: DepTerm2];
/** Fourth telescope binder `[name, type]`; a type callback receives the 3 earlier bound variables. */
export type Binder3 = readonly [name: string, type: DepTerm3];
/** Fifth telescope binder `[name, type]`; a type callback receives the 4 earlier bound variables. */
export type Binder4 = readonly [name: string, type: DepTerm4];
/** Sixth telescope binder `[name, type]`; a type callback receives the 5 earlier bound variables. */
export type Binder5 = readonly [name: string, type: DepTerm5];
/** Seventh telescope binder `[name, type]`; a type callback receives the 6 earlier bound variables. */
export type Binder6 = readonly [name: string, type: DepTerm6];
/** Eighth telescope binder `[name, type]`; a type callback receives the 7 earlier bound variables. */
export type Binder7 = readonly [name: string, type: DepTerm7];
/**
 * Arity-erased `[name, type]` binder whose type callback receives all earlier bound variables as a
 * rest parameter. This is the shape `openBinders` consumes and the element type past the eighth binder.
 */
export type BinderEntry = readonly [name: string, type: DepTermN];

/**
 * Telescope of exactly 1 binder. `Binders1` … `Binders8` type each position so its domain callback
 * receives the variables bound before it; they select the matching `forall`, `fun`, `exists` and `ctor` overloads.
 */
export type Binders1 = readonly [Binder0];
/** Telescope of exactly 2 binders. See `Binders1`. */
export type Binders2 = readonly [Binder0, Binder1];
/** Telescope of exactly 3 binders. See `Binders1`. */
export type Binders3 = readonly [Binder0, Binder1, Binder2];
/** Telescope of exactly 4 binders. See `Binders1`. */
export type Binders4 = readonly [Binder0, Binder1, Binder2, Binder3];
/** Telescope of exactly 5 binders. See `Binders1`. */
export type Binders5 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4];
/** Telescope of exactly 6 binders. See `Binders1`. */
export type Binders6 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5];
/** Telescope of exactly 7 binders. See `Binders1`. */
export type Binders7 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5, Binder6];
/** Telescope of exactly 8 binders. See `Binders1`. */
export type Binders8 = readonly [Binder0, Binder1, Binder2, Binder3, Binder4, Binder5, Binder6, Binder7];
/** Telescope of 9 or more binders: the first eight keep per-position callback typing, the rest are `BinderEntry`. */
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
    if (typeof hint !== "string") throw new TypeCheckError("binder hint must be a string");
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
    (acc, b) => markCanonical({ kind, name: b.hint, type: b.type, body: abstract(acc, b.placeholder) }),
    toTerm(body),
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
  return Object.freeze({ kind: "ctor_spec", arity: fields.length, fields: Object.freeze([...fields]), result });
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
    (acc, b) =>
      app(
        EXISTS_CONST,
        b.type,
        markCanonical({ kind: "lam", name: b.hint, type: b.type, body: abstract(acc, b.placeholder) }),
      ),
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
 * Opens a binder: replaces `bvar 0` of `body` with `value`, shifting any loose
 * bound variables inside `value` when descending under inner binders.
 */
export function instantiate(body: TermInput, value: TermInput): Term {
  return instantiateMetered(toTerm(body), toTerm(value));
}

/** Metered `instantiate` that invokes `onVisit` for every visited AST node. */
export function instantiateMetered(root: Term, valTerm: Term, onVisit?: () => void): Term {
  const valClosed = isClosedFrom(valTerm, 0);

  type Frame =
    | { stage: 0; node: Term; depth: number }
    | { stage: 1; orig: App | Lam | Pi | Let };

  const work: Frame[] = [{ stage: 0, node: root, depth: 0 }];
  const out: Term[] = [];

  while (work.length > 0) {
    const f = work.pop()!;
    if (f.stage === 1) {
      const orig = f.orig;
      if (orig.kind === "app") {
        const arg = out.pop()!;
        const fn = out.pop()!;
        out.push(fn === orig.fn && arg === orig.arg ? orig : markCanonical({ kind: "app", fn, arg }));
      } else if (orig.kind === "lam" || orig.kind === "pi") {
        const inner = out.pop()!;
        const type = out.pop()!;
        out.push(
          type === orig.type && inner === orig.body
            ? orig
            : markCanonical({ kind: orig.kind, name: orig.name, type, body: inner }),
        );
      } else {
        const inner = out.pop()!;
        const val = out.pop()!;
        const type = out.pop()!;
        out.push(
          type === orig.type && val === orig.value && inner === orig.body
            ? orig
            : markCanonical({ kind: "let", name: orig.name, type, value: val, body: inner }),
        );
      }
      continue;
    }

    onVisit?.();
    const t = f.node;
    const tBound = boundDepth.get(t);
    if (tBound !== undefined && tBound <= f.depth) {
      out.push(t);
      continue;
    }
    switch (t.kind) {
      case "bvar":
        if (t.index === f.depth) {
          out.push(valClosed || f.depth === 0 ? valTerm : shiftLooseBVars(valTerm, f.depth, 0, onVisit));
        } else if (t.index > f.depth) {
          out.push(markCanonical({ kind: "bvar", index: t.index - 1 }));
        } else {
          out.push(t);
        }
        break;
      case "sort":
      case "fvar":
      case "const":
        out.push(t);
        break;
      case "app":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.arg, depth: f.depth });
        work.push({ stage: 0, node: t.fn, depth: f.depth });
        break;
      case "lam":
      case "pi":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.body, depth: f.depth + 1 });
        work.push({ stage: 0, node: t.type, depth: f.depth });
        break;
      case "let":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.body, depth: f.depth + 1 });
        work.push({ stage: 0, node: t.value, depth: f.depth });
        work.push({ stage: 0, node: t.type, depth: f.depth });
        break;
    }
  }

  return out[0]!;
}

/**
 * Closes a binder: replaces the free variable `name` with `bvar 0` (shifting
 * any pre-existing loose bound variables outward so they are not captured).
 */
export function abstract(term: TermInput, name: string): Term {
  if (typeof name !== "string") throw new TypeCheckError("abstract variable name must be a string");
  return abstractMetered(toTerm(term), name);
}

/** Metered `abstract` that invokes `onVisit` for every visited AST node. */
export function abstractMetered(root: Term, name: string, onVisit?: () => void): Term {
  type Frame =
    | { stage: 0; node: Term; depth: number }
    | { stage: 1; orig: App | Lam | Pi | Let };

  const work: Frame[] = [{ stage: 0, node: root, depth: 0 }];
  const out: Term[] = [];

  while (work.length > 0) {
    const f = work.pop()!;
    if (f.stage === 1) {
      const orig = f.orig;
      if (orig.kind === "app") {
        const arg = out.pop()!;
        const fn = out.pop()!;
        out.push(fn === orig.fn && arg === orig.arg ? orig : markCanonical({ kind: "app", fn, arg }));
      } else if (orig.kind === "lam" || orig.kind === "pi") {
        const inner = out.pop()!;
        const type = out.pop()!;
        out.push(
          type === orig.type && inner === orig.body
            ? orig
            : markCanonical({ kind: orig.kind, name: orig.name, type, body: inner }),
        );
      } else {
        const inner = out.pop()!;
        const val = out.pop()!;
        const type = out.pop()!;
        out.push(
          type === orig.type && val === orig.value && inner === orig.body
            ? orig
            : markCanonical({ kind: "let", name: orig.name, type, value: val, body: inner }),
        );
      }
      continue;
    }

    onVisit?.();
    const t = f.node;
    switch (t.kind) {
      case "fvar":
        out.push(t.name === name ? markCanonical({ kind: "bvar", index: f.depth }) : t);
        break;
      case "bvar":
        out.push(t.index >= f.depth ? markCanonical({ kind: "bvar", index: t.index + 1 }) : t);
        break;
      case "sort":
      case "const":
        out.push(t);
        break;
      case "app":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.arg, depth: f.depth });
        work.push({ stage: 0, node: t.fn, depth: f.depth });
        break;
      case "lam":
      case "pi":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.body, depth: f.depth + 1 });
        work.push({ stage: 0, node: t.type, depth: f.depth });
        break;
      case "let":
        work.push({ stage: 1, orig: t });
        work.push({ stage: 0, node: t.body, depth: f.depth + 1 });
        work.push({ stage: 0, node: t.value, depth: f.depth });
        work.push({ stage: 0, node: t.type, depth: f.depth });
        break;
    }
  }

  return out[0]!;
}

function validateDistinctLocals(locals: readonly Local[]): void {
  const seen = new Set<string>();
  for (const local of locals) {
    if (!local || typeof local !== "object" || typeof local.name !== "string" || local.name.length === 0) {
      throw new TypeCheckError("local entry must have a non-empty string name");
    }
    if (seen.has(local.name)) {
      throw new TypeCheckError(`duplicate local variable "${local.name}"`);
    }
    seen.add(local.name);
  }
}

/** `∀ locals, body`: binds each local in turn, innermost last. Later local types may mention earlier locals. */
export function piOver(locals: readonly Local[], body: TermInput): Term {
  validateDistinctLocals(locals);
  return locals.reduceRight<Term>(
    (acc, local) =>
      markCanonical({ kind: "pi", name: local.name, type: toTerm(local.type), body: abstract(acc, local.name) }),
    toTerm(body),
  );
}

/** `fun locals => body`, the lambda counterpart of `piOver`. */
export function lamOver(locals: readonly Local[], body: TermInput): Term {
  validateDistinctLocals(locals);
  return locals.reduceRight<Term>(
    (acc, local) =>
      markCanonical({ kind: "lam", name: local.name, type: toTerm(local.type), body: abstract(acc, local.name) }),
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

function equalsTerm(left: Term, right: Term): boolean {
  const stack: Array<[Term, Term]> = [[left, right]];
  while (stack.length > 0) {
    const [a, b] = stack.pop()!;
    if (a === b) continue;
    if (a.kind !== b.kind) return false;
    switch (a.kind) {
      case "sort":
        if (a.level !== (b as Sort).level) return false;
        break;
      case "bvar":
        if (a.index !== (b as BVar).index) return false;
        break;
      case "fvar":
        if (a.name !== (b as FVar).name) return false;
        break;
      case "const": {
        const other = b as Const;
        if (
          a.name !== other.name ||
          a.levels.length !== other.levels.length ||
          !a.levels.every((level, i) => level === other.levels[i])
        ) {
          return false;
        }
        break;
      }
      case "app": {
        const other = b as App;
        stack.push([a.arg, other.arg], [a.fn, other.fn]);
        break;
      }
      case "lam":
      case "pi": {
        const other = b as Lam | Pi;
        stack.push([a.body, other.body], [a.type, other.type]);
        break;
      }
      case "let": {
        const other = b as Let;
        stack.push([a.body, other.body], [a.value, other.value], [a.type, other.type]);
        break;
      }
    }
  }
  return true;
}

/** Structural equality that ignores binder names, so it is equality up to renaming of bound variables. */
export function equals(a: TermInput, b: TermInput): boolean {
  return equalsTerm(toTerm(a), toTerm(b));
}

function hasLooseBVarTerm(root: Term, targetIndex: number): boolean {
  const rootBound = boundDepth.get(root);
  if (rootBound !== undefined && rootBound <= targetIndex) return false;
  const stack: Array<[Term, number]> = [[root, targetIndex]];
  while (stack.length > 0) {
    const [term, index] = stack.pop()!;
    const d = boundDepth.get(term);
    if (d !== undefined && d <= index) continue;
    switch (term.kind) {
      case "bvar":
        if (term.index === index) return true;
        break;
      case "sort":
      case "fvar":
      case "const":
        break;
      case "app":
        stack.push([term.arg, index], [term.fn, index]);
        break;
      case "lam":
      case "pi":
        stack.push([term.body, index + 1], [term.type, index]);
        break;
      case "let":
        stack.push([term.body, index + 1], [term.value, index]);
        stack.push([term.type, index]);
        break;
    }
  }
  return false;
}

/** True if `bvar index`, counted from outside `term`, occurs in it. `hasLooseBVar(body, 0)` asks whether a binder is used. */
export function hasLooseBVar(term: TermInput, index = 0): boolean {
  return hasLooseBVarTerm(toTerm(term), index);
}

function isClosedFrom(root: Term, startDepth: number): boolean {
  const rootBound = boundDepth.get(root);
  if (rootBound !== undefined) return rootBound <= startDepth;
  const stack: Array<[Term, number]> = [[root, startDepth]];
  while (stack.length > 0) {
    const [t, depth] = stack.pop()!;
    const d = boundDepth.get(t);
    if (d !== undefined) {
      if (d > depth) return false;
      continue;
    }
    switch (t.kind) {
      case "bvar":
        if (t.index >= depth) return false;
        break;
      case "sort":
      case "fvar":
      case "const":
        break;
      case "app":
        stack.push([t.arg, depth], [t.fn, depth]);
        break;
      case "lam":
      case "pi":
        stack.push([t.body, depth + 1], [t.type, depth]);
        break;
      case "let":
        stack.push([t.body, depth + 1], [t.value, depth], [t.type, depth]);
        break;
    }
  }
  return true;
}

/** True if no bound variable points outside the term. */
export function isClosed(term: TermInput): boolean {
  return isClosedFrom(toTerm(term), 0);
}

function collect(root: Term, kind: "fvar" | "const", out: Set<string>): Set<string> {
  const stack: Term[] = [root];
  const visited = new Set<Term>();
  while (stack.length > 0) {
    const term = stack.pop()!;
    if (visited.has(term)) continue;
    visited.add(term);
    switch (term.kind) {
      case "fvar":
      case "const":
        if (term.kind === kind) out.add(term.name);
        break;
      case "sort":
      case "bvar":
        break;
      case "app":
        stack.push(term.arg, term.fn);
        break;
      case "lam":
      case "pi":
        stack.push(term.body, term.type);
        break;
      case "let":
        stack.push(term.body, term.value, term.type);
        break;
    }
  }
  return out;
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

/**
 * The `Environment`: a store of kernel-checked declarations and the API for adding to it and
 * checking terms against it.
 *
 * Declarations come in two layers. The typed builders (`axiom`, `def`, `theorem`, `inductive`)
 * take binder lists and callbacks and return arity-checked symbol handles. The `add*` methods take
 * closed terms directly. Both go through the same kernel checks, and a declaration that fails is
 * rolled back. Most of the type-level code below exists so `inductive` can infer the arity of the
 * type, each constructor and the recursor from its options.
 */
import { buildRecursor, declareInductive } from "./inductive.js";
import type { InductiveInfo } from "./inductive.js";
import { Kernel, TypeCheckError } from "./kernel.js";
import type { KernelHost, KernelOptions, RecursorParts } from "./kernel.js";
import { registerPrelude } from "./prelude.js";
import { print } from "./print.js";
import { prove } from "./prove.js";
import type { ProveOptions } from "./prove.js";
import {
  Type,
  app,
  assertUniverseLevel,
  closeBinders,
  constSym,
  constant,
  fnSym,
  freeVars,
  isClosed,
  isHandle,
  largeRecSym,
  openBinders,
  resolveDepTerm,
  smallRecSym,
  sym,
  toTerm,
} from "./term.js";
import type {
  Binder1,
  Binder2,
  Binder3,
  Binder4,
  BinderEntry,
  Binders1,
  Binders2,
  Binders3,
  Binders4,
  Binders5,
  Binders6,
  Binders7,
  Binders8,
  ConstSym,
  CtorSpec,
  DeclRef,
  DepTerm1,
  DepTerm2,
  DepTerm3,
  DepTerm4,
  DepTerm5,
  DepTerm6,
  DepTerm7,
  DepTerm8,
  DepTermN,
  FnSym,
  RecSym,
  Sym,
  TermInput,
  TupleOf,
} from "./term.js";
import type { Context, Declaration, FVar, InductiveSpec, Local, RecDecl, Sort, Term } from "./types.js";

const MAX_RECURSOR_SPECIALIZATIONS = 32;

/** Raw AST inductive specification accepting `TermInput` values (`addInductive`). */
export interface InductiveSpecInput {
  readonly name: string;
  readonly numParams: number;
  readonly type: TermInput;
  readonly ctors: ReadonlyArray<{ readonly name: string; readonly type: TermInput }>;
}

// ── Type-level helpers for `env.inductive` ──────────────────────────────────
// Arithmetic on literal number types via tuple lengths. Each helper widens to `number` when an
// input is the wide `number`, so non-literal options still type-check with a looser result.

type BuildTuple<N extends number, Acc extends unknown[] = []> = number extends N
  ? unknown[]
  : Acc["length"] extends N
    ? Acc
    : BuildTuple<N, [...Acc, unknown]>;

type Add<A extends number, B extends number> = number extends A
  ? number
  : number extends B
    ? number
    : [...BuildTuple<A>, ...BuildTuple<B>]["length"] & number;

/** Recursor arity: P params, the motive, M minor premises, K indices, then the major premise. */
type RecArity<P extends number, M extends number, K extends number> = number extends P
  ? number
  : number extends M
    ? number
    : number extends K
      ? number
      : [...BuildTuple<P>, unknown, ...BuildTuple<M>, ...BuildTuple<K>, unknown]["length"] & number;

type UnionToIntersection<U> = (U extends unknown ? (k: U) => void : never) extends (k: infer I) => void ? I : never;
type LastOf<U> = UnionToIntersection<U extends unknown ? () => U : never> extends () => infer R ? R : never;
/** Counts union members one at a time; gives up and returns `number` past 16 to bound recursion depth. */
type KeyCountBounded<U, Acc extends unknown[] = []> = [U] extends [never]
  ? Acc["length"]
  : [LastOf<U>] extends [never]
    ? number
    : Acc["length"] extends 16
      ? number
      : KeyCountBounded<Exclude<U, LastOf<U>>, [...Acc, unknown]>;

type KeyCount<Obj> = [keyof Obj] extends [never]
  ? 0
  : string extends keyof Obj
    ? number
    : KeyCountBounded<keyof Obj>;

/**
 * Index binder lists typed with preceding parameter + index `FVar`s in scope.
 * `IndicesP_N` is the `indices` list for an inductive with P parameters and N indices; only the
 * combinations that `env.inductive` has an overload for are defined. This one: 0 parameters, 1 index.
 */
export type Indices0_1 = Binders1;
/** `indices` for 0 parameters and 2 indices; the second index binder can depend on the first. */
export type Indices0_2 = Binders2;
/** `indices` for 1 parameter and 1 index; the index binder sees the parameter. */
export type Indices1_1 = readonly [Binder1];
/** `indices` for 1 parameter and 2 indices; the second index sees the parameter and the first index. */
export type Indices1_2 = readonly [Binder1, Binder2];
/** `indices` for 2 parameters and 1 index; the index binder sees both parameters. */
export type Indices2_1 = readonly [Binder2];
/** `indices` for 2 parameters and 2 indices; the second index sees both parameters and the first index. */
export type Indices2_2 = readonly [Binder2, Binder3];
/** `indices` for 3 parameters and 1 index; the index binder sees all three parameters. */
export type Indices3_1 = readonly [Binder3];
/** `indices` for 4 parameters and 1 index; the index binder sees all four parameters. */
export type Indices4_1 = readonly [Binder4];

/**
 * Specification for a single constructor in `env.inductive` (plain `{ fields?, result? }` or `ctor(fields, result?)`).
 * `result` receives the field `FVar`s; when it is omitted the constructor targets the type applied to
 * its parameters only, with no index arguments.
 */
export type CtorBuilderSpec =
  | CtorSpec<number>
  | {
      readonly fields?: readonly BinderEntry[];
      readonly result?: TermInput | ((...fields: FVar[]) => TermInput);
    };

type CtorFieldCount<C> = C extends CtorSpec<infer N>
  ? N
  : C extends { readonly fields: infer F }
    ? F extends readonly unknown[]
      ? F["length"] & number
      : 0
    : 0;

/**
 * Type-level guess at whether `.rec` eliminates into any universe, used to type the recursor handle.
 * An explicit `largeElim` wins. Otherwise a non-`Prop` universe gives `true`; in `Prop`, zero constructors
 * give `true`, one gives `boolean` (it depends on the fields, which are not inspected here), and more give
 * `false`. The runtime value comes from `declareInductive`.
 */
type InferLargeElim<U extends Sort, Large extends boolean | undefined, NumMinors extends number> = Large extends boolean
  ? Large
  : 0 extends U["level"]
    ? number extends U["level"]
      ? boolean
      : NumMinors extends 0
        ? true
        : NumMinors extends 1
          ? boolean
          : false
    : true;

type ReservedBundleKeys =
  | keyof FnSym<number>
  | keyof ConstSym
  | keyof Function
  | "__proto__"
  | "ctors"
  | "rec";

/**
 * Typed bundle returned by `env.inductive(...)`:
 * acts directly as the type constructor symbol (`ConstSym` or `FnSym`), exposes `.ctors` and `.rec`,
 * and also attaches non-reserved constructor handles directly by short name (`Le.refl`, `Le.step`, `List.nil`, `List.cons`).
 */
export type InductiveBundle<
  TypeArity extends number,
  Ctors extends Record<string, CtorBuilderSpec>,
  NumParams extends number,
  RecTotalArity extends number,
  Large extends boolean,
> = Sym<TypeArity> & {
  readonly ctors: {
    readonly [K in keyof Ctors & string]: Sym<Add<NumParams, CtorFieldCount<Ctors[K]>>>;
  };
  readonly rec: RecSym<RecTotalArity, Large>;
} & {
  readonly [K in Exclude<keyof Ctors & string, ReservedBundleKeys>]: Sym<Add<NumParams, CtorFieldCount<Ctors[K]>>>;
};

/** Options accepted by `env.inductive(...)`. */
export interface InductiveBuilderOptions<
  NumParams extends number = 0,
  NumIndices extends number = 0,
  ParamsSpec = undefined,
  IndicesSpec = undefined,
  U extends Sort = Sort<1>,
  Large extends boolean | undefined = undefined,
  Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
> {
  /** Type name; constructors are declared as `name.<ctor>` and the recursor as `name.rec`. */
  readonly name: string;
  /** Parameter binders, fixed across all constructors and passed to `ctors` as `FVar`s. */
  readonly params?: ParamsSpec;
  /** Index binders, opened with the parameters in scope; constructors choose index values via `result`. */
  readonly indices?: IndicesSpec;
  /** Universe the type lives in; defaults to `Type`. */
  readonly universe?: U;
  /**
   * Expected elimination strength. It is checked against what the kernel derives: a mismatch throws
   * `TypeCheckError` and the declaration is rolled back. Setting it also fixes the type of `.rec`.
   */
  readonly largeElim?: Large;
  /**
   * Builds the constructor specs, given the type constructor (`self`, taking parameters then indices)
   * and the parameter `FVar`s. Keys are constructor names; a key already prefixed with `name.` is used
   * as is. Omitting `ctors` declares a type with no constructors.
   */
  readonly ctors?: (
    self: Sym<Add<NumParams, NumIndices>>,
    ...params: TupleOf<FVar, NumParams>
  ) => Ctors;
}

type InductiveResult<
  NumParams extends number,
  NumIndices extends number,
  U extends Sort,
  Large extends boolean | undefined,
  Ctors extends Record<string, CtorBuilderSpec>,
> = InductiveBundle<
  Add<NumParams, NumIndices>,
  Ctors,
  NumParams,
  RecArity<NumParams, KeyCount<Ctors>, NumIndices>,
  InferLargeElim<U, Large, KeyCount<Ctors>>
>;

// Constructor short names that would shadow a `Function` member or a symbol-handle field. Such
// constructors are left off the bundle itself and are reachable only through `.ctors`.
const RESERVED_BUNDLE_KEYS = new Set<string>([
  "__proto__",
  "constructor",
  "length",
  "name",
  "arguments",
  "caller",
  "prototype",
  "apply",
  "bind",
  "call",
  "toString",
  "valueOf",
  "kind",
  "levels",
  "arity",
  "term",
  "ctors",
  "rec",
]);

const RESERVED_DECL_NAMES = new Set<string>(["Prop", "Type", "Sort", "fun", "forall", "exists", "let", "_"]);

function assertDeclName(name: string): void {
  if (
    typeof name !== "string" ||
    name.length === 0 ||
    RESERVED_DECL_NAMES.has(name) ||
    /[\s\u0000-\u001f\u007f-\u009f]/.test(name)
  ) {
    throw new TypeCheckError(`invalid declaration name ${JSON.stringify(name)}`);
  }
}

function assertClosedDeclarationTerm(term: Term): void {
  if (!isClosed(term)) {
    throw new TypeCheckError("declaration contains a loose bound variable");
  }
  const fvs = freeVars(term);
  if (fvs.size > 0) {
    const first = fvs.values().next().value!;
    throw new TypeCheckError(`unknown free variable "${first}"`);
  }
}

function cloneInductiveInfo(info: InductiveInfo): InductiveInfo {
  return Object.freeze({
    name: info.name,
    numParams: info.numParams,
    numIndices: info.numIndices,
    level: info.level,
    type: info.type,
    ctors: info.ctors,
    largeElim: info.largeElim,
    recursors: new Map(info.recursors),
  });
}

// The prelude is checked once per module load; `withPrelude` hands out independent clones of it.
let preludeCache: Environment | undefined;

function resolveDeclName(ref: DeclRef): string {
  if (typeof ref === "string") return ref;
  if ((typeof ref === "object" || typeof ref === "function") && ref !== null && typeof ref.name === "string") {
    return ref.name;
  }
  throw new TypeError("expected a declaration name or symbol handle");
}

/**
 * A set of checked declarations, and the entry point for type checking against them.
 *
 * Nothing enters the environment without passing the kernel, so every `theorem` in it has a
 * proof term that was verified, and every `def` is well-typed.
 */
export class Environment {
  #decls = new Map<string, Declaration>();
  #inductives = new Map<string, InductiveInfo>();
  readonly #options: KernelOptions;
  readonly #kernel: Kernel;

  constructor(options: KernelOptions = {}) {
    this.#options = options;
    const host: KernelHost = {
      get: (name: string) => this.#decls.get(name),
      recursor: (decl: RecDecl, level: number) => this.#getRecursor(decl, level),
    };
    this.#kernel = new Kernel(host, options);
  }

  /** A new environment holding the standard logic and data declarations: `And`, `Eq`, `Nat`, and so on. */
  static withPrelude(options?: KernelOptions): Environment {
    if (!preludeCache) {
      const env = new Environment();
      registerPrelude(env);
      preludeCache = env;
    }
    return preludeCache.#cloneWithOptions(options ?? preludeCache.#options);
  }

  /** An independent copy: declarations and recursor caches added to one are not seen by the other. */
  clone(): Environment {
    return this.#cloneWithOptions(this.#options);
  }

  #cloneWithOptions(options: KernelOptions): Environment {
    const copy = new Environment(options);
    copy.#decls = new Map(this.#decls);
    copy.#inductives = new Map();
    for (const [name, info] of this.#inductives) {
      copy.#inductives.set(name, cloneInductiveInfo(info));
    }
    return copy;
  }

  // ── Lookup ──

  /** The declaration for a name or handle, or `undefined` if nothing by that name is declared. */
  get(ref: DeclRef): Declaration | undefined {
    return this.#decls.get(resolveDeclName(ref));
  }

  /** Whether a declaration exists under the given name or handle's name. */
  has(ref: DeclRef): boolean {
    return this.#decls.has(resolveDeclName(ref));
  }

  /** Declared names, in the order they were added. */
  names(): string[] {
    return [...this.#decls.keys()];
  }

  /** The type of a declared constant or handle. A recursor with large elimination needs the motive's universe level. */
  typeOf(ref: DeclRef, ...levels: number[]): Term {
    const name = resolveDeclName(ref);
    let resolvedLevels: readonly number[] = levels;
    if (levels.length === 0 && typeof ref !== "string") {
      if (isHandle(ref)) {
        resolvedLevels = ref.term.levels;
      } else if ("levels" in ref && Array.isArray((ref as { levels?: unknown }).levels)) {
        resolvedLevels = (ref as { levels: readonly number[] }).levels;
      }
    }
    return this.#kernel.infer(constant(name, ...resolvedLevels));
  }

  #getRecursor(decl: RecDecl, level: number): RecursorParts {
    assertUniverseLevel(level);
    const info = this.#inductives.get(decl.inductive);
    if (!info) throw new TypeCheckError(`no inductive type behind ${decl.name}`);
    if (!info.largeElim && level !== 0) {
      throw new TypeCheckError(`"${decl.name}" only eliminates into Prop and takes no universe level`);
    }
    const normLevel = level === 0 ? 0 : level;
    let parts = info.recursors.get(normLevel);
    if (!parts) {
      parts = buildRecursor(info, normLevel);
      if (info.recursors.size >= MAX_RECURSOR_SPECIALIZATIONS) {
        const oldest = info.recursors.keys().next().value;
        if (oldest !== undefined) info.recursors.delete(oldest);
      }
      info.recursors.set(normLevel, parts);
    }
    return parts;
  }

  // ── Typed Handle-Returning Declarations ──

  /** Declares `axiom name : type` and returns a 0-ary `ConstSym` or arity-checked `FnSym<N>`. */
  axiom(name: string, type: TermInput): ConstSym;
  axiom(name: string, binders: Binders1, retType: DepTerm1): FnSym<1>;
  axiom(name: string, binders: Binders2, retType: DepTerm2): FnSym<2>;
  axiom(name: string, binders: Binders3, retType: DepTerm3): FnSym<3>;
  axiom(name: string, binders: Binders4, retType: DepTerm4): FnSym<4>;
  axiom(name: string, binders: Binders5, retType: DepTerm5): FnSym<5>;
  axiom(name: string, binders: Binders6, retType: DepTerm6): FnSym<6>;
  axiom(name: string, binders: Binders7, retType: DepTerm7): FnSym<7>;
  axiom(name: string, binders: Binders8, retType: DepTerm8): FnSym<8>;
  axiom<const B extends readonly [BinderEntry, ...BinderEntry[]]>(
    name: string,
    binders: B,
    retType: DepTermN,
  ): FnSym<B["length"]>;
  axiom(
    name: string,
    typeOrBinders: TermInput | readonly BinderEntry[],
    maybeRetType?: DepTermN,
  ): ConstSym | FnSym<number> {
    if (Array.isArray(typeOrBinders)) {
      const binders = typeOrBinders as readonly BinderEntry[];
      if (binders.length === 0) throw new TypeError("axiom binders must be non-empty; omit binders for a 0-ary axiom");
      const opened = openBinders(binders);
      const ret = resolveDepTerm(maybeRetType!, opened.map((b) => b.fvar));
      this.addAxiom(name, closeBinders("pi", opened, ret));
      return fnSym(name, binders.length);
    }
    this.addAxiom(name, typeOrBinders as TermInput);
    return constSym(name);
  }

  /** Declares `def name : type := value` and returns a 0-ary `ConstSym` or arity-checked `FnSym<N>`. */
  def(name: string, type: TermInput, value: TermInput): ConstSym;
  def(name: string, binders: Binders1, retType: DepTerm1, body: DepTerm1): FnSym<1>;
  def(name: string, binders: Binders2, retType: DepTerm2, body: DepTerm2): FnSym<2>;
  def(name: string, binders: Binders3, retType: DepTerm3, body: DepTerm3): FnSym<3>;
  def(name: string, binders: Binders4, retType: DepTerm4, body: DepTerm4): FnSym<4>;
  def(name: string, binders: Binders5, retType: DepTerm5, body: DepTerm5): FnSym<5>;
  def(name: string, binders: Binders6, retType: DepTerm6, body: DepTerm6): FnSym<6>;
  def(name: string, binders: Binders7, retType: DepTerm7, body: DepTerm7): FnSym<7>;
  def(name: string, binders: Binders8, retType: DepTerm8, body: DepTerm8): FnSym<8>;
  def<const B extends readonly [BinderEntry, ...BinderEntry[]]>(
    name: string,
    binders: B,
    retType: DepTermN,
    body: DepTermN,
  ): FnSym<B["length"]>;
  def(
    name: string,
    typeOrBinders: TermInput | readonly BinderEntry[],
    valueOrRetType: DepTermN,
    maybeBody?: DepTermN,
  ): ConstSym | FnSym<number> {
    if (Array.isArray(typeOrBinders)) {
      const binders = typeOrBinders as readonly BinderEntry[];
      if (binders.length === 0) throw new TypeError("def binders must be non-empty; omit binders for a 0-ary def");
      const opened = openBinders(binders);
      const vars = opened.map((b) => b.fvar);
      const ret = resolveDepTerm(valueOrRetType, vars);
      const val = resolveDepTerm(maybeBody!, vars);
      this.addDefinition(name, closeBinders("pi", opened, ret), closeBinders("lam", opened, val));
      return fnSym(name, binders.length);
    }
    this.addDefinition(name, typeOrBinders as TermInput, valueOrRetType as TermInput);
    return constSym(name);
  }

  /** Declares `theorem name : prop := proof` (verifying `prop : Prop`) and returns a `ConstSym` or `FnSym<N>`. */
  theorem(name: string, prop: TermInput, proof: TermInput): ConstSym;
  theorem(name: string, binders: Binders1, prop: DepTerm1, proof: DepTerm1): FnSym<1>;
  theorem(name: string, binders: Binders2, prop: DepTerm2, proof: DepTerm2): FnSym<2>;
  theorem(name: string, binders: Binders3, prop: DepTerm3, proof: DepTerm3): FnSym<3>;
  theorem(name: string, binders: Binders4, prop: DepTerm4, proof: DepTerm4): FnSym<4>;
  theorem(name: string, binders: Binders5, prop: DepTerm5, proof: DepTerm5): FnSym<5>;
  theorem(name: string, binders: Binders6, prop: DepTerm6, proof: DepTerm6): FnSym<6>;
  theorem(name: string, binders: Binders7, prop: DepTerm7, proof: DepTerm7): FnSym<7>;
  theorem(name: string, binders: Binders8, prop: DepTerm8, proof: DepTerm8): FnSym<8>;
  theorem<const B extends readonly [BinderEntry, ...BinderEntry[]]>(
    name: string,
    binders: B,
    prop: DepTermN,
    proof: DepTermN,
  ): FnSym<B["length"]>;
  theorem(
    name: string,
    propOrBinders: TermInput | readonly BinderEntry[],
    proofOrPropFn: DepTermN,
    maybeProofFn?: DepTermN,
  ): ConstSym | FnSym<number> {
    if (Array.isArray(propOrBinders)) {
      const binders = propOrBinders as readonly BinderEntry[];
      if (binders.length === 0) throw new TypeError("theorem binders must be non-empty; omit binders for a 0-ary theorem");
      const opened = openBinders(binders);
      const vars = opened.map((b) => b.fvar);
      const prop = resolveDepTerm(proofOrPropFn, vars);
      const proof = resolveDepTerm(maybeProofFn!, vars);
      this.addTheorem(name, closeBinders("pi", opened, prop), closeBinders("lam", opened, proof));
      return fnSym(name, binders.length);
    }
    this.addTheorem(name, propOrBinders as TermInput, proofOrPropFn as TermInput);
    return constSym(name);
  }

  /**
   * Declares an inductive type with optional parameters, indices, universe (default `Type`),
   * and named constructors, returning a typed `InductiveBundle` (`Self` + `.ctors` + `.rec` + short constructor properties).
   */
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<0, 0, undefined, undefined, U, Large, Ctors>,
  ): InductiveResult<0, 0, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<0, 1, undefined, Indices0_1, U, Large, Ctors> & { readonly indices: Indices0_1 },
  ): InductiveResult<0, 1, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<0, 2, undefined, Indices0_2, U, Large, Ctors> & { readonly indices: Indices0_2 },
  ): InductiveResult<0, 2, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<1, 0, Binders1, undefined, U, Large, Ctors> & { readonly params: Binders1 },
  ): InductiveResult<1, 0, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<1, 1, Binders1, Indices1_1, U, Large, Ctors> & {
      readonly params: Binders1;
      readonly indices: Indices1_1;
    },
  ): InductiveResult<1, 1, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<1, 2, Binders1, Indices1_2, U, Large, Ctors> & {
      readonly params: Binders1;
      readonly indices: Indices1_2;
    },
  ): InductiveResult<1, 2, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<2, 0, Binders2, undefined, U, Large, Ctors> & { readonly params: Binders2 },
  ): InductiveResult<2, 0, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<2, 1, Binders2, Indices2_1, U, Large, Ctors> & {
      readonly params: Binders2;
      readonly indices: Indices2_1;
    },
  ): InductiveResult<2, 1, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<2, 2, Binders2, Indices2_2, U, Large, Ctors> & {
      readonly params: Binders2;
      readonly indices: Indices2_2;
    },
  ): InductiveResult<2, 2, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<3, 0, Binders3, undefined, U, Large, Ctors> & { readonly params: Binders3 },
  ): InductiveResult<3, 0, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<3, 1, Binders3, Indices3_1, U, Large, Ctors> & {
      readonly params: Binders3;
      readonly indices: Indices3_1;
    },
  ): InductiveResult<3, 1, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<4, 0, Binders4, undefined, U, Large, Ctors> & { readonly params: Binders4 },
  ): InductiveResult<4, 0, U, Large, Ctors>;
  inductive<
    U extends Sort = Sort<1>,
    Large extends boolean | undefined = undefined,
    const Ctors extends Record<string, CtorBuilderSpec> = Record<never, CtorBuilderSpec>,
  >(
    options: InductiveBuilderOptions<4, 1, Binders4, Indices4_1, U, Large, Ctors> & {
      readonly params: Binders4;
      readonly indices: Indices4_1;
    },
  ): InductiveResult<4, 1, U, Large, Ctors>;
  inductive(options: {
    readonly name: string;
    readonly params?: readonly BinderEntry[];
    readonly indices?: readonly BinderEntry[];
    readonly universe?: Sort;
    readonly largeElim?: boolean;
    readonly ctors?: (...args: any[]) => Record<string, CtorBuilderSpec>;
  }): any {
    const { name } = options;
    assertDeclName(name);
    const paramSpecs: readonly BinderEntry[] = options.params ?? [];
    const indexSpecs: readonly BinderEntry[] = options.indices ?? [];
    const universe: Term = toTerm(options.universe ?? Type);

    const paramsOpened = openBinders(paramSpecs);
    const paramVars = paramsOpened.map((b) => b.fvar);
    const indicesOpened = openBinders(indexSpecs, paramVars);
    const numParams = paramsOpened.length;
    const numIndices = indicesOpened.length;
    const indType = closeBinders("pi", [...paramsOpened, ...indicesOpened], universe);

    const selfSym = sym(name, numParams + numIndices);
    const rawCtors: Record<string, CtorBuilderSpec> = options.ctors ? options.ctors(selfSym, ...paramVars) : {};

    const builtCtors: Array<{
      readonly shortName: string;
      readonly fullName: string;
      readonly fieldCount: number;
      readonly type: Term;
    }> = [];
    for (const [shortName, ctorSpec] of Object.entries(rawCtors)) {
      const fullName = shortName.startsWith(`${name}.`) ? shortName : `${name}.${shortName}`;
      assertDeclName(fullName);
      const fieldSpecs: readonly BinderEntry[] = ctorSpec.fields ?? [];
      const fieldsOpened = openBinders(fieldSpecs);
      const fieldVars = fieldsOpened.map((b) => b.fvar);
      const target =
        ctorSpec.result !== undefined
          ? resolveDepTerm(ctorSpec.result, fieldVars)
          : app(constant(name), ...paramVars);
      const ctorType = closeBinders("pi", [...paramsOpened, ...fieldsOpened], target);
      builtCtors.push({ shortName, fullName, fieldCount: fieldsOpened.length, type: ctorType });
    }

    let info!: InductiveInfo;
    this.#guarded(name, () => {
      info = declareInductive(
        {
          name,
          numParams,
          type: indType,
          ctors: builtCtors.map((c) => ({ name: c.fullName, type: c.type })),
        },
        this.#kernel,
        (decl) => this.#define(decl),
      );
      if (options.largeElim !== undefined && info.largeElim !== options.largeElim) {
        throw new TypeCheckError(
          `inductive ${name}: largeElim is ${info.largeElim}, but options specified ${options.largeElim}`,
        );
      }
      this.#inductives.set(name, info);
    });

    const ctorHandles: Record<string, ConstSym | FnSym<number>> = Object.create(null);
    for (const c of builtCtors) {
      Object.defineProperty(ctorHandles, c.shortName, {
        value: sym(c.fullName, numParams + c.fieldCount),
        enumerable: true,
        configurable: false,
        writable: false,
      });
    }

    const recArity = numParams + 1 + builtCtors.length + numIndices + 1;
    const recHandle = info.largeElim ? largeRecSym(`${name}.rec`, recArity) : smallRecSym(`${name}.rec`, recArity);

    const bundle = Object.assign(selfSym, {
      ctors: Object.freeze(ctorHandles),
      rec: recHandle,
    });

    for (const [shortName, handle] of Object.entries(ctorHandles)) {
      if (!RESERVED_BUNDLE_KEYS.has(shortName)) {
        Object.defineProperty(bundle, shortName, {
          value: handle,
          enumerable: true,
          configurable: false,
          writable: false,
        });
      }
    }

    return Object.freeze(bundle);
  }

  // ── Low-level AST declaration methods ──

  /** Assumes `name : type` without proof. */
  addAxiom(name: string, type: TermInput): this {
    return this.#guarded(name, () => {
      assertDeclName(name);
      const typeTerm = toTerm(type);
      assertClosedDeclarationTerm(typeTerm);
      this.#kernel.inferSort(typeTerm);
      this.#define(Object.freeze({ kind: "axiom", name, type: typeTerm }));
    });
  }

  /** Adds `def name : type := value` after checking the value against the type. */
  addDefinition(name: string, type: TermInput, value: TermInput): this {
    return this.#guarded(name, () => {
      assertDeclName(name);
      const typeTerm = toTerm(type);
      const valueTerm = toTerm(value);
      assertClosedDeclarationTerm(typeTerm);
      assertClosedDeclarationTerm(valueTerm);
      this.#kernel.inferSort(typeTerm);
      this.#kernel.check(valueTerm, typeTerm);
      this.#define(Object.freeze({ kind: "def", name, type: typeTerm, value: valueTerm }));
    });
  }

  /** Adds `theorem name : type := value`. The type must be a proposition and the value a proof of it. */
  addTheorem(name: string, type: TermInput, value: TermInput): this {
    return this.#guarded(name, () => {
      assertDeclName(name);
      const typeTerm = toTerm(type);
      const valueTerm = toTerm(value);
      assertClosedDeclarationTerm(typeTerm);
      assertClosedDeclarationTerm(valueTerm);
      if (this.#kernel.inferSort(typeTerm) !== 0) {
        throw new TypeCheckError(`the statement ${print(typeTerm)} is not a proposition; use a def for data`);
      }
      this.#kernel.check(valueTerm, typeTerm);
      this.#define(Object.freeze({ kind: "theorem", name, type: typeTerm, value: valueTerm }));
    });
  }

  /** Adds an inductive type from a closed `InductiveSpec` and generates its recursor `name.rec`. */
  addInductive(specInput: InductiveSpec | InductiveSpecInput): this {
    if (!specInput || typeof specInput !== "object") {
      throw new TypeCheckError("inductive specification must be an object");
    }
    return this.#guarded(specInput.name, () => {
      assertDeclName(specInput.name);
      if (!Array.isArray(specInput.ctors)) {
        throw new TypeCheckError(`inductive ${specInput.name}: ctors must be an array`);
      }
      const spec: InductiveSpec = {
        name: specInput.name,
        numParams: specInput.numParams,
        type: toTerm(specInput.type),
        ctors: specInput.ctors.map((c) => {
          if (!c || typeof c !== "object") throw new TypeCheckError("constructor spec must be an object");
          assertDeclName(c.name);
          return { name: c.name, type: toTerm(c.type) };
        }),
      };
      const info = declareInductive(spec, this.#kernel, (decl) => this.#define(decl));
      this.#inductives.set(spec.name, info);
    });
  }

  // ── Checking terms ──

  /** Infers the type of a term. Throws `TypeCheckError` if the term is ill-typed. */
  infer(term: TermInput, ctx: Context = []): Term {
    const canonCtx = this.#checkContext(ctx);
    return this.#kernel.infer(toTerm(term), canonCtx);
  }

  /** Throws `TypeCheckError` unless `term` has type `type`. */
  check(term: TermInput, type: TermInput, ctx: Context = []): void {
    const termNode = toTerm(term);
    const typeNode = toTerm(type);
    const canonCtx = this.#checkContext(ctx);
    this.#kernel.check(termNode, typeNode, canonCtx);
  }

  /** True if `term` has type `type`. */
  hasType(term: TermInput, type: TermInput, ctx: Context = []): boolean {
    try {
      this.check(term, type, ctx);
      return true;
    } catch (error) {
      if (error instanceof TypeCheckError) return false;
      throw error;
    }
  }

  /** Weak head normal form of a well-typed term. */
  whnf(term: TermInput, ctx: Context = []): Term {
    const termNode = toTerm(term);
    const canonCtx = this.#checkContext(ctx);
    this.#kernel.infer(termNode, canonCtx);
    return this.#kernel.whnf(termNode, canonCtx);
  }

  /** Full normal form of a well-typed term: `Nat.add(nat(2), nat(2))` becomes `nat(4)`. */
  normalize(term: TermInput, ctx: Context = []): Term {
    const termNode = toTerm(term);
    const canonCtx = this.#checkContext(ctx);
    this.#kernel.infer(termNode, canonCtx);
    return this.#kernel.normalize(termNode, canonCtx);
  }

  /** Definitional equality of two well-typed terms: equal after computation, eta and proof irrelevance. */
  isDefEq(a: TermInput, b: TermInput, ctx: Context = []): boolean {
    const left = toTerm(a);
    const right = toTerm(b);
    const canonCtx = this.#checkContext(ctx);
    this.#kernel.infer(left, canonCtx);
    this.#kernel.infer(right, canonCtx);
    return this.#kernel.isDefEq(left, right, canonCtx);
  }

  /** Searches for a proof/inhabitant of `goal` and verifies it through `check`, returning `null` if none is found within bounds. */
  prove(goal: TermInput, options: ProveOptions = {}): Term | null {
    return prove(this, goal, options);
  }

  // ── Private helpers ──

  /** Records an already-checked declaration; redeclaring a name throws `TypeCheckError`. */
  #define(decl: Declaration): void {
    assertDeclName(decl.name);
    if (this.#decls.has(decl.name)) throw new TypeCheckError(`"${decl.name}" is already declared`);
    this.#decls.set(decl.name, Object.freeze(decl));
  }

  /** Runs `action` as a transaction and labels any type error with the declaration it came from. */
  #guarded(name: string, action: () => void): this {
    try {
      this.#transaction(action);
    } catch (error) {
      if (error instanceof TypeCheckError && error.declaration === undefined) {
        error.declaration = name;
        error.message = `${name}: ${error.message}`;
      }
      throw error;
    }
    return this;
  }

  /**
   * Restores the declaration and inductive maps if `action` throws, so an inductive whose
   * constructors were partly defined before a failure leaves nothing behind.
   */
  #transaction(action: () => void): void {
    const decls = new Map(this.#decls);
    const inductives = new Map(this.#inductives);
    try {
      action();
    } catch (error) {
      this.#decls = decls;
      this.#inductives = inductives;
      throw error;
    }
  }

  /** Checks that context names are unique and each entry's type is a valid type under the entries before it. */
  #checkContext(ctx: Context): Context {
    if (!Array.isArray(ctx)) throw new TypeCheckError("context must be an array");
    const seen = new Set<string>();
    const checked: Local[] = [];
    for (const entry of ctx) {
      if (!entry || typeof entry !== "object" || typeof entry.name !== "string" || entry.name.length === 0) {
        throw new TypeCheckError("context entry must have a non-empty string name");
      }
      if (seen.has(entry.name)) {
        throw new TypeCheckError(`duplicate context variable "${entry.name}"`);
      }
      const canonType = toTerm(entry.type);
      this.#kernel.inferSort(canonType, checked);
      seen.add(entry.name);
      checked.push(Object.freeze({ name: entry.name, type: canonType }));
    }
    return checked;
  }
}

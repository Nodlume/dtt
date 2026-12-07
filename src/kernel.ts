/**
 * The trusted kernel of the type theory: type inference, reduction and definitional equality for
 * universes (`Sort 0` is the impredicative Prop), dependent functions, let, and inductive types
 * eliminated by recursors. Declarations and the recursors' types and rules come from a `KernelHost`.
 */
import { print } from "./print.js";
import {
  TypeCheckError,
  abstractMetered,
  app,
  assertUniverseLevel,
  equals,
  freeVars,
  freshName,
  fvar,
  instantiateMetered,
  isClosed,
  sort,
  spine,
  toTerm,
} from "./term.js";
import type { Const, Context, Declaration, Lam, Let, Local, Pi, RecDecl, Term } from "./types.js";

export { TypeCheckError } from "./term.js";

/** A recursor's type and its computation rules, for one universe level of the motive. */
export interface RecursorParts {
  /** The recursor's type; its arguments are parameters, motive, minor premises, indices, then the major premise. */
  readonly type: Term;
  /** One closed term per constructor: `fun params motive minors fields => minor fields ihs`. */
  readonly rules: readonly Term[];
}

/** What the kernel needs from an environment. */
export interface KernelHost {
  /** The declaration named `name`, or `undefined` if none; only `def` declarations are unfolded by `whnf`. */
  get(name: string): Declaration | undefined;
  /** `decl`'s recursor with its motive in universe `level`; the kernel passes 0 for recursors without large elimination. */
  recursor(decl: RecDecl, level: number): RecursorParts;
}

/** Optional kernel resource limits. */
export interface KernelOptions {
  /** Maximum reduction and checking steps per kernel call. Default: 250_000. */
  readonly maxSteps?: number;
  /** Maximum recursion depth per kernel call. Default: 2_048. */
  readonly maxDepth?: number;
}

interface KernelLocal extends Local {
  readonly value?: Term;
}

type KernelContext = readonly KernelLocal[];

interface Budget {
  steps: number;
  exceeded: boolean;
  readonly maxSteps: number;
  readonly maxDepth: number;
}

const MAX_ERROR_UNFOLD_STEPS = 4_096;

function tickStep(budget: Budget): void {
  if (budget.steps++ >= budget.maxSteps) {
    budget.exceeded = true;
    throw new TypeCheckError(`kernel reduction step limit (${budget.maxSteps}) exceeded`);
  }
}

function tick(budget: Budget, depth: number): void {
  if (depth > budget.maxDepth) {
    budget.exceeded = true;
    throw new TypeCheckError(`term exceeds maximum kernel nesting depth (${budget.maxDepth})`);
  }
  tickStep(budget);
}

function assertNoLooseBVars(root: Term, messagePrefix?: string): void {
  if (isClosed(root)) return;
  const stack: Array<[Term, number]> = [[root, 0]];
  while (stack.length > 0) {
    const [t, depth] = stack.pop()!;
    switch (t.kind) {
      case "bvar":
        if (t.index >= depth) {
          throw new TypeCheckError(
            messagePrefix ?? `loose bound variable #${t.index - depth}`,
          );
        }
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
}

function assertVariablesInScope(term: Term, scopeNames: ReadonlySet<string>): void {
  for (const fv of freeVars(term)) {
    if (!scopeNames.has(fv)) {
      throw new TypeCheckError(`unknown free variable "${fv}"`);
    }
  }
}

function substituteLocalDefs(term: Term, local: KernelLocal, budget: Budget): Term {
  if (local.value === undefined || !freeVars(term).has(local.name)) return term;
  const tickSubst = () => tickStep(budget);
  return instantiateMetered(abstractMetered(term, local.name, tickSubst), local.value, tickSubst);
}

function unfoldAllLocalDefs(term: Term, ctx: KernelContext): Term {
  let out = term;
  let remaining = MAX_ERROR_UNFOLD_STEPS;
  const tickFmt = () => {
    if (--remaining < 0) throw new Error("fmt_limit");
  };
  for (let i = ctx.length - 1; i >= 0; i--) {
    const entry = ctx[i]!;
    if (entry.value !== undefined && freeVars(out).has(entry.name)) {
      try {
        out = instantiateMetered(abstractMetered(out, entry.name, tickFmt), entry.value, tickFmt);
      } catch {
        return out;
      }
    }
  }
  return out;
}

/**
 * The trusted core: type inference, reduction and definitional equality.
 *
 * Every method validates canonical term structure, verifies all free variables belong to `ctx`,
 * prevents binder hints from capturing undeclared free variables, and enforces step and depth budgets.
 */
export class Kernel {
  readonly #host: KernelHost;
  readonly #maxSteps: number;
  readonly #maxDepth: number;

  constructor(host: KernelHost, options: KernelOptions = {}) {
    this.#host = host;
    const maxSteps = options.maxSteps ?? 250_000;
    const maxDepth = options.maxDepth ?? 2_048;
    if (!Number.isSafeInteger(maxSteps) || maxSteps < 1) {
      throw new RangeError("maxSteps must be a positive safe integer");
    }
    if (!Number.isSafeInteger(maxDepth) || maxDepth < 1) {
      throw new RangeError("maxDepth must be a positive safe integer");
    }
    this.#maxSteps = maxSteps;
    this.#maxDepth = maxDepth;
  }

  #newBudget(): Budget {
    return { steps: 0, exceeded: false, maxSteps: this.#maxSteps, maxDepth: this.#maxDepth };
  }

  #prepareContext(ctx: Context, budget: Budget): { kctx: KernelLocal[]; names: Set<string> } {
    if (!Array.isArray(ctx)) {
      throw new TypeCheckError("context must be an array");
    }
    const names = new Set<string>();
    const kctx: KernelLocal[] = [];
    for (const entry of ctx) {
      if (!entry || typeof entry !== "object" || typeof entry.name !== "string" || entry.name.length === 0) {
        throw new TypeCheckError("context entry must have a non-empty string name");
      }
      if (names.has(entry.name)) {
        throw new TypeCheckError(`duplicate context variable "${entry.name}"`);
      }
      const canonType = toTerm(entry.type);
      assertNoLooseBVars(canonType, `context entry "${entry.name}" has a loose bound variable in its type`);
      assertVariablesInScope(canonType, names);
      this.#inferSort(canonType, kctx, budget, 0);
      names.add(entry.name);
      kctx.push({ name: entry.name, type: canonType });
    }
    return { kctx, names };
  }

  /** Infers the type of a term, checking it along the way. */
  infer(term: Term, ctx: Context = []): Term {
    const canon = toTerm(term);
    const budget = this.#newBudget();
    const { kctx, names } = this.#prepareContext(ctx, budget);
    assertNoLooseBVars(canon);
    assertVariablesInScope(canon, names);
    return this.#infer(canon, kctx, budget, 0);
  }

  /** Checks that `term` is a type and returns the universe level it lives in. */
  inferSort(term: Term, ctx: Context = []): number {
    const canon = toTerm(term);
    const budget = this.#newBudget();
    const { kctx, names } = this.#prepareContext(ctx, budget);
    assertNoLooseBVars(canon);
    assertVariablesInScope(canon, names);
    return this.#inferSort(canon, kctx, budget, 0);
  }

  /** Checks that `term` has type `expected`, up to definitional equality. */
  check(term: Term, expected: Term, ctx: Context = []): void {
    const canonTerm = toTerm(term);
    const canonExpected = toTerm(expected);
    const budget = this.#newBudget();
    const { kctx, names } = this.#prepareContext(ctx, budget);
    assertNoLooseBVars(canonTerm);
    assertNoLooseBVars(canonExpected);
    assertVariablesInScope(canonTerm, names);
    assertVariablesInScope(canonExpected, names);
    this.#inferSort(canonExpected, kctx, budget, 0);
    const actual = this.#infer(canonTerm, kctx, budget, 0);
    if (!this.#isDefEq(actual, canonExpected, kctx, budget, 0)) {
      throw new TypeCheckError(
        `type mismatch\n  the term     ${show(canonTerm)}\n  has type     ${show(actual)}\n  but expected ${show(canonExpected)}`,
      );
    }
  }

  /** Reduces to weak head normal form: beta, delta (definitions), zeta (let) and iota (recursors). */
  whnf(term: Term, ctx: Context = []): Term {
    const canon = toTerm(term);
    assertNoLooseBVars(canon, "cannot reduce a term with loose bound variables");
    const budget = this.#newBudget();
    const { kctx, names } = this.#prepareContext(ctx, budget);
    assertVariablesInScope(canon, names);
    return this.#whnf(canon, kctx, budget, 0);
  }

  /** Reduces everywhere, including under binders. */
  normalize(term: Term, ctx: Context = []): Term {
    const canon = toTerm(term);
    assertNoLooseBVars(canon, "cannot normalize a term with loose bound variables");
    const budget = this.#newBudget();
    const { kctx, names } = this.#prepareContext(ctx, budget);
    assertVariablesInScope(canon, names);
    return this.#normalize(canon, kctx, budget, 0);
  }

  /** Definitional equality: equal after reduction, up to typed eta and proof irrelevance. */
  isDefEq(a: Term, b: Term, ctx: Context = []): boolean {
    const left = toTerm(a);
    const right = toTerm(b);
    assertNoLooseBVars(left, "cannot compare terms with loose bound variables");
    assertNoLooseBVars(right, "cannot compare terms with loose bound variables");
    const budget = this.#newBudget();
    const { kctx, names } = this.#prepareContext(ctx, budget);
    assertVariablesInScope(left, names);
    assertVariablesInScope(right, names);
    return this.#isDefEq(left, right, kctx, budget, 0);
  }

  #infer(term: Term, ctx: KernelContext, budget: Budget, depth: number): Term {
    tick(budget, depth);
    switch (term.kind) {
      case "sort":
        assertUniverseLevel(term.level);
        return sort(term.level + 1);
      case "bvar":
        throw new TypeCheckError(`loose bound variable #${term.index}`);
      case "fvar": {
        for (let i = ctx.length - 1; i >= 0; i--) {
          if (ctx[i]!.name === term.name) return ctx[i]!.type;
        }
        throw new TypeCheckError(`unknown free variable "${term.name}"`);
      }
      case "const":
        return this.#constType(term);
      case "app": {
        const fnType = this.#whnf(this.#infer(term.fn, ctx, budget, depth + 1), ctx, budget, depth + 1);
        if (fnType.kind !== "pi") {
          throw new TypeCheckError(
            `function expected: ${show(unfoldAllLocalDefs(term.fn, ctx))} has type ${show(unfoldAllLocalDefs(fnType, ctx))}, so it cannot be applied to ${show(unfoldAllLocalDefs(term.arg, ctx))}`,
          );
        }
        const argType = this.#infer(term.arg, ctx, budget, depth + 1);
        if (!this.#isDefEq(argType, fnType.type, ctx, budget, depth + 1)) {
          throw new TypeCheckError(
            `type mismatch in ${show(unfoldAllLocalDefs(term, ctx))}\n  the argument ${show(unfoldAllLocalDefs(term.arg, ctx))}\n  has type     ${show(unfoldAllLocalDefs(argType, ctx))}\n  but expected ${show(unfoldAllLocalDefs(fnType.type, ctx))}`,
          );
        }
        return instantiateMetered(fnType.body, term.arg, () => tickStep(budget));
      }
      case "lam": {
        this.#inferSort(term.type, ctx, budget, depth + 1);
        const local = this.#open(term, ctx);
        const tickSubst = () => tickStep(budget);
        const bodyType = this.#infer(
          instantiateMetered(term.body, fvar(local.name), tickSubst),
          [...ctx, local],
          budget,
          depth + 1,
        );
        return toTerm({ kind: "pi", name: term.name, type: term.type, body: abstractMetered(bodyType, local.name, tickSubst) });
      }
      case "pi": {
        const domain = this.#inferSort(term.type, ctx, budget, depth + 1);
        const local = this.#open(term, ctx);
        const codomain = this.#inferSort(
          instantiateMetered(term.body, fvar(local.name), () => tickStep(budget)),
          [...ctx, local],
          budget,
          depth + 1,
        );
        return sort(codomain === 0 ? 0 : Math.max(domain, codomain));
      }
      case "let": {
        this.#inferSort(term.type, ctx, budget, depth + 1);
        const valActual = this.#infer(term.value, ctx, budget, depth + 1);
        if (!this.#isDefEq(valActual, term.type, ctx, budget, depth + 1)) {
          throw new TypeCheckError(
            `type mismatch\n  the term     ${show(unfoldAllLocalDefs(term.value, ctx))}\n  has type     ${show(unfoldAllLocalDefs(valActual, ctx))}\n  but expected ${show(unfoldAllLocalDefs(term.type, ctx))}`,
          );
        }
        const local = this.#open(term, ctx);
        const localWithDef: KernelLocal = { name: local.name, type: term.type, value: term.value };
        const bodyType = this.#infer(
          instantiateMetered(term.body, fvar(local.name), () => tickStep(budget)),
          [...ctx, localWithDef],
          budget,
          depth + 1,
        );
        return substituteLocalDefs(bodyType, localWithDef, budget);
      }
    }
  }

  #inferSort(term: Term, ctx: KernelContext, budget: Budget, depth: number): number {
    const type = this.#whnf(this.#infer(term, ctx, budget, depth + 1), ctx, budget, depth + 1);
    if (type.kind !== "sort") {
      throw new TypeCheckError(
        `type expected: ${show(unfoldAllLocalDefs(term, ctx))} has type ${show(unfoldAllLocalDefs(type, ctx))}, which is not a universe`,
      );
    }
    return type.level;
  }

  #whnf(term: Term, ctx: KernelContext, budget: Budget, depth: number): Term {
    let t = term;
    let localCtx = ctx;
    const openedLets: KernelLocal[] = [];
    const closeLets = (res: Term): Term => {
      let out = res;
      for (let i = openedLets.length - 1; i >= 0; i--) {
        out = substituteLocalDefs(out, openedLets[i]!, budget);
      }
      return out;
    };

    for (;;) {
      tick(budget, depth);
      if (t.kind === "let") {
        if (isClosed(t.body)) {
          t = t.body;
          continue;
        }
        const local = this.#open(t, localCtx);
        const localWithDef: KernelLocal = { name: local.name, type: t.type, value: t.value };
        openedLets.push(localWithDef);
        localCtx = [...localCtx, localWithDef];
        t = instantiateMetered(t.body, fvar(local.name), () => tickStep(budget));
        continue;
      }
      if (t.kind === "fvar") {
        let localVal: Term | undefined;
        for (let i = localCtx.length - 1; i >= 0; i--) {
          if (localCtx[i]!.name === t.name) {
            localVal = localCtx[i]!.value;
            break;
          }
        }
        if (localVal === undefined) return closeLets(t);
        t = localVal;
        continue;
      }
      if (t.kind === "const") {
        const decl = this.#host.get(t.name);
        if (decl?.kind !== "def") return closeLets(t);
        t = decl.value;
        continue;
      }
      if (t.kind !== "app") return closeLets(t);

      const [head0, args] = spine(t);
      let head = this.#whnf(head0, localCtx, budget, depth + 1);
      if (head.kind === "lam") {
        let used = 0;
        while (head.kind === "lam" && used < args.length) {
          tick(budget, depth);
          head = instantiateMetered(head.body, args[used]!, () => tickStep(budget));
          used++;
        }
        t = app(head, ...args.slice(used));
        continue;
      }
      if (head.kind === "const") {
        const reduced = this.#iota(head, args, localCtx, budget, depth + 1);
        if (reduced) {
          t = reduced;
          continue;
        }
      }
      if (head === head0) return closeLets(t);
      t = app(head, ...args);
    }
  }

  #normalize(term: Term, ctx: KernelContext, budget: Budget, depth: number): Term {
    tick(budget, depth);
    const t = this.#whnf(term, ctx, budget, depth + 1);
    switch (t.kind) {
      case "sort":
      case "bvar":
      case "fvar":
      case "const":
        return t;
      case "app": {
        const [head, args] = spine(t);
        return app(
          this.#normalize(head, ctx, budget, depth + 1),
          ...args.map((arg) => this.#normalize(arg, ctx, budget, depth + 1)),
        );
      }
      case "lam":
      case "pi": {
        const type = this.#normalize(t.type, ctx, budget, depth + 1);
        const local = this.#open(t, ctx);
        const tickSubst = () => tickStep(budget);
        const body = this.#normalize(
          instantiateMetered(t.body, fvar(local.name), tickSubst),
          [...ctx, local],
          budget,
          depth + 1,
        );
        return toTerm({ kind: t.kind, name: t.name, type, body: abstractMetered(body, local.name, tickSubst) });
      }
      case "let":
        return t;
    }
  }

  #isDefEq(a: Term, b: Term, ctx: KernelContext, budget: Budget, depth: number): boolean {
    tick(budget, depth);
    if (equals(a, b)) return true;
    const x = this.#whnf(a, ctx, budget, depth + 1);
    const y = this.#whnf(b, ctx, budget, depth + 1);
    if (equals(x, y)) return true;

    if (x.kind === "sort" && y.kind === "sort") return x.level === y.level;
    if ((x.kind === "lam" && y.kind === "lam") || (x.kind === "pi" && y.kind === "pi")) {
      const other = y as Lam | Pi;
      if (this.#isDefEq(x.type, other.type, ctx, budget, depth + 1)) {
        const local = this.#open(x, ctx, other.body);
        const v = fvar(local.name);
        const tickSubst = () => tickStep(budget);
        if (
          this.#isDefEq(
            instantiateMetered(x.body, v, tickSubst),
            instantiateMetered(other.body, v, tickSubst),
            [...ctx, local],
            budget,
            depth + 1,
          )
        ) {
          return true;
        }
      }
    } else if (x.kind === "lam" || y.kind === "lam") {
      // Typed eta: `fun (x : A) => f x` equals `f` only when `f` has a `Pi` type with domain definitionally equal to `A`.
      const [lambda, other] = x.kind === "lam" ? [x, y] : [y as Lam, x];
      if (this.#hasCompatiblePiDomain(other, lambda.type, ctx, budget, depth + 1)) {
        const local = this.#open(lambda, ctx, other);
        const v = fvar(local.name);
        if (
          this.#isDefEq(
            instantiateMetered(lambda.body, v, () => tickStep(budget)),
            app(other, v),
            [...ctx, local],
            budget,
            depth + 1,
          )
        ) {
          return true;
        }
      }
    } else if (x.kind === "app" && y.kind === "app") {
      const [headX, argsX] = spine(x);
      const [headY, argsY] = spine(y);
      if (
        argsX.length === argsY.length &&
        this.#isDefEq(headX, headY, ctx, budget, depth + 1) &&
        argsX.every((arg, i) => this.#isDefEq(arg, argsY[i]!, ctx, budget, depth + 1))
      ) {
        return true;
      }
    }
    return this.#proofIrrelevant(x, y, ctx, budget, depth + 1);
  }

  #hasCompatiblePiDomain(
    fnTerm: Term,
    expectedDomain: Term,
    ctx: KernelContext,
    budget: Budget,
    depth: number,
  ): boolean {
    try {
      const otherType = this.#whnf(this.#infer(fnTerm, ctx, budget, depth + 1), ctx, budget, depth + 1);
      if (otherType.kind !== "pi") return false;
      return this.#isDefEq(expectedDomain, otherType.type, ctx, budget, depth + 1);
    } catch (error) {
      if (error instanceof TypeCheckError && !budget.exceeded) {
        return false;
      }
      throw error;
    }
  }

  /** Any two proofs of the same proposition are equal. */
  #proofIrrelevant(a: Term, b: Term, ctx: KernelContext, budget: Budget, depth: number): boolean {
    try {
      const typeA = this.#infer(a, ctx, budget, depth + 1);
      const sortA = this.#whnf(this.#infer(typeA, ctx, budget, depth + 1), ctx, budget, depth + 1);
      if (sortA.kind !== "sort" || sortA.level !== 0) return false;
      const typeB = this.#infer(b, ctx, budget, depth + 1);
      return this.#isDefEq(typeA, typeB, ctx, budget, depth + 1);
    } catch (error) {
      if (error instanceof TypeCheckError && !budget.exceeded) {
        return false;
      }
      throw error;
    }
  }

  /**
   * A recursor with large elimination takes exactly one universe level, its motive's;
   * every other constant takes none.
   */
  #constType(term: Const): Term {
    const decl = this.#host.get(term.name);
    if (!decl) throw new TypeCheckError(`unknown constant "${term.name}"`);
    term.levels.forEach(assertUniverseLevel);
    if (decl.kind !== "rec") {
      if (term.levels.length > 0) throw new TypeCheckError(`"${term.name}" does not take universe levels`);
      return decl.type;
    }
    if (decl.largeElim) {
      if (term.levels.length !== 1) {
        throw new TypeCheckError(
          `"${term.name}" needs the universe of its motive: write ${term.name}.{0} to prove a proposition, ${term.name}.{1} to compute a value`,
        );
      }
      return this.#host.recursor(decl, term.levels[0]!).type;
    }
    if (term.levels.length > 0) {
      throw new TypeCheckError(`"${term.name}" only eliminates into Prop and takes no universe level`);
    }
    return this.#host.recursor(decl, 0).type;
  }

  /** Iota: a recursor applied to a constructor computes by that constructor's rule. */
  #iota(head: Const, args: readonly Term[], ctx: KernelContext, budget: Budget, depth: number): Term | undefined {
    const decl = this.#host.get(head.name);
    if (decl?.kind !== "rec") return undefined;
    if (decl.largeElim ? head.levels.length !== 1 : head.levels.length !== 0) return undefined;
    const beforeIndices = decl.numParams + 1 + decl.numMinors;
    const majorIndex = beforeIndices + decl.numIndices;
    if (args.length <= majorIndex) return undefined;
    const level = decl.largeElim ? head.levels[0]! : 0;
    assertUniverseLevel(level);

    const [ctorHead, ctorArgs] = spine(this.#whnf(args[majorIndex]!, ctx, budget, depth + 1));
    if (ctorHead.kind !== "const" || ctorHead.levels.length !== 0) return undefined;
    const ctor = this.#host.get(ctorHead.name);
    if (ctor?.kind !== "ctor" || ctor.inductive !== decl.inductive) return undefined;
    if (ctorArgs.length !== ctor.numParams + ctor.numFields) return undefined;

    const rule = this.#host.recursor(decl, level).rules[ctor.index]!;
    return app(
      rule,
      ...args.slice(0, beforeIndices),
      ...ctorArgs.slice(ctor.numParams),
      ...args.slice(majorIndex + 1),
    );
  }

  /**
   * Makes a fresh hypothesis for a binder, avoiding both `ctx` and any free variables
   * already occurring inside `binder.body` (and any peer term `extra`), so raw `fvar`s
   * inside `binder.body` can never be captured by binder opening.
   */
  #open(binder: Lam | Pi | Let, ctx: KernelContext, extra?: Term): Local {
    const avoid = freeVars(binder.body);
    if (extra !== undefined) {
      for (const fv of freeVars(extra)) avoid.add(fv);
    }
    const name = freshName(
      binder.name,
      (candidate) => avoid.has(candidate) || ctx.some((entry) => entry.name === candidate),
    );
    return { name, type: binder.type };
  }
}

function show(term: Term): string {
  try {
    return print(term);
  } catch {
    return "<term>";
  }
}

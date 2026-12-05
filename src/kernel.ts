import { print } from "./print.js";
import { abstract, app, equals, freshName, fvar, instantiate, spine } from "./term.js";
import type { Const, Context, Declaration, Lam, Local, Pi, RecDecl, Term } from "./types.js";

/** Raised when a term is ill-typed or a declaration is rejected. */
export class TypeCheckError extends Error {
  /** The declaration being checked when the error occurred, if any. */
  declaration?: string;

  constructor(message: string) {
    super(message);
    this.name = "TypeCheckError";
  }
}

/** A recursor's type and its computation rules, for one universe level of the motive. */
export interface RecursorParts {
  readonly type: Term;
  /** One closed term per constructor: `fun params motive minors fields => minor fields ihs`. */
  readonly rules: readonly Term[];
}

/** What the kernel needs from an environment. */
export interface KernelHost {
  get(name: string): Declaration | undefined;
  recursor(decl: RecDecl, level: number): RecursorParts;
}

/**
 * The trusted core: type inference, reduction and definitional equality.
 *
 * Every method expects terms without loose bound variables whose free variables are all in `ctx`.
 * `whnf`, `normalize` and `isDefEq` additionally expect well-typed input and may not terminate otherwise;
 * `Environment` checks that before calling them.
 */
export class Kernel {
  private readonly host: KernelHost;

  constructor(host: KernelHost) {
    this.host = host;
  }

  /** Infers the type of a term, checking it along the way. */
  infer(term: Term, ctx: Context = []): Term {
    switch (term.kind) {
      case "sort":
        assertLevel(term.level);
        return { kind: "sort", level: term.level + 1 };
      case "bvar":
        throw new TypeCheckError(`loose bound variable #${term.index}`);
      case "fvar": {
        for (let i = ctx.length - 1; i >= 0; i--) {
          if (ctx[i]!.name === term.name) return ctx[i]!.type;
        }
        throw new TypeCheckError(`unknown free variable "${term.name}"`);
      }
      case "const":
        return this.constType(term);
      case "app": {
        const fnType = this.whnf(this.infer(term.fn, ctx));
        if (fnType.kind !== "pi") {
          throw new TypeCheckError(
            `function expected: ${show(term.fn)} has type ${show(fnType)}, so it cannot be applied to ${show(term.arg)}`,
          );
        }
        const argType = this.infer(term.arg, ctx);
        if (!this.isDefEq(argType, fnType.type, ctx)) {
          throw new TypeCheckError(
            `type mismatch in ${show(term)}\n  the argument ${show(term.arg)}\n  has type     ${show(argType)}\n  but expected ${show(fnType.type)}`,
          );
        }
        return instantiate(fnType.body, term.arg);
      }
      case "lam": {
        this.inferSort(term.type, ctx);
        const local = this.open(term, ctx);
        const bodyType = this.infer(instantiate(term.body, fvar(local.name)), [...ctx, local]);
        return { kind: "pi", name: term.name, type: term.type, body: abstract(bodyType, local.name) };
      }
      case "pi": {
        const domain = this.inferSort(term.type, ctx);
        const local = this.open(term, ctx);
        const codomain = this.inferSort(instantiate(term.body, fvar(local.name)), [...ctx, local]);
        // Prop is impredicative: a function type into a proposition is a proposition.
        return { kind: "sort", level: codomain === 0 ? 0 : Math.max(domain, codomain) };
      }
      case "let":
        this.inferSort(term.type, ctx);
        this.check(term.value, term.type, ctx);
        return this.infer(instantiate(term.body, term.value), ctx);
    }
  }

  /** Checks that `term` is a type and returns the universe level it lives in. */
  inferSort(term: Term, ctx: Context = []): number {
    const type = this.whnf(this.infer(term, ctx));
    if (type.kind !== "sort") {
      throw new TypeCheckError(`type expected: ${show(term)} has type ${show(type)}, which is not a universe`);
    }
    return type.level;
  }

  /** Checks that `term` has type `expected`, up to definitional equality. */
  check(term: Term, expected: Term, ctx: Context = []): void {
    const actual = this.infer(term, ctx);
    if (!this.isDefEq(actual, expected, ctx)) {
      throw new TypeCheckError(`type mismatch\n  the term     ${show(term)}\n  has type     ${show(actual)}\n  but expected ${show(expected)}`);
    }
  }

  /** Reduces to weak head normal form: beta, delta (definitions), zeta (let) and iota (recursors). */
  whnf(term: Term): Term {
    let t = term;
    for (;;) {
      if (t.kind === "let") {
        t = instantiate(t.body, t.value);
        continue;
      }
      if (t.kind === "const") {
        const decl = this.host.get(t.name);
        if (decl?.kind !== "def") return t;
        t = decl.value;
        continue;
      }
      if (t.kind !== "app") return t;

      const [head0, args] = spine(t);
      let head = this.whnf(head0);
      if (head.kind === "lam") {
        let used = 0;
        while (head.kind === "lam" && used < args.length) {
          head = instantiate(head.body, args[used]!);
          used++;
        }
        t = app(head, ...args.slice(used));
        continue;
      }
      if (head.kind === "const") {
        const reduced = this.iota(head, args);
        if (reduced) {
          t = reduced;
          continue;
        }
      }
      if (head === head0) return t;
      t = app(head, ...args);
    }
  }

  /** Reduces everywhere, including under binders. */
  normalize(term: Term, ctx: Context = []): Term {
    const t = this.whnf(term);
    switch (t.kind) {
      case "sort":
      case "bvar":
      case "fvar":
      case "const":
        return t;
      case "app": {
        const [head, args] = spine(t);
        return app(this.normalize(head, ctx), ...args.map((arg) => this.normalize(arg, ctx)));
      }
      case "lam":
      case "pi": {
        const type = this.normalize(t.type, ctx);
        const local = this.open(t, ctx);
        const body = this.normalize(instantiate(t.body, fvar(local.name)), [...ctx, local]);
        return { kind: t.kind, name: t.name, type, body: abstract(body, local.name) };
      }
      case "let":
        // Unreachable: whnf never returns a let.
        return t;
    }
  }

  /** Definitional equality: equal after reduction, up to eta and proof irrelevance. */
  isDefEq(a: Term, b: Term, ctx: Context = []): boolean {
    if (equals(a, b)) return true;
    const x = this.whnf(a);
    const y = this.whnf(b);
    if (equals(x, y)) return true;

    if (x.kind === "sort" && y.kind === "sort") return x.level === y.level;
    if ((x.kind === "lam" && y.kind === "lam") || (x.kind === "pi" && y.kind === "pi")) {
      const other = y as Lam | Pi;
      if (this.isDefEq(x.type, other.type, ctx)) {
        const local = this.open(x, ctx);
        const v = fvar(local.name);
        if (this.isDefEq(instantiate(x.body, v), instantiate(other.body, v), [...ctx, local])) return true;
      }
    } else if (x.kind === "lam" || y.kind === "lam") {
      // Eta: `fun x => f x` equals `f`.
      const [lambda, other] = x.kind === "lam" ? [x, y] : [y as Lam, x];
      const local = this.open(lambda, ctx);
      const v = fvar(local.name);
      if (this.isDefEq(instantiate(lambda.body, v), app(other, v), [...ctx, local])) return true;
    } else if (x.kind === "app" && y.kind === "app") {
      const [headX, argsX] = spine(x);
      const [headY, argsY] = spine(y);
      if (
        argsX.length === argsY.length &&
        this.isDefEq(headX, headY, ctx) &&
        argsX.every((arg, i) => this.isDefEq(arg, argsY[i]!, ctx))
      ) {
        return true;
      }
    }
    return this.proofIrrelevant(x, y, ctx);
  }

  /** Any two proofs of the same proposition are equal. */
  private proofIrrelevant(a: Term, b: Term, ctx: Context): boolean {
    try {
      const typeA = this.infer(a, ctx);
      const sortA = this.whnf(this.infer(typeA, ctx));
      if (sortA.kind !== "sort" || sortA.level !== 0) return false;
      return this.isDefEq(typeA, this.infer(b, ctx), ctx);
    } catch (error) {
      if (error instanceof TypeCheckError) return false;
      throw error;
    }
  }

  private constType(term: Const): Term {
    const decl = this.host.get(term.name);
    if (!decl) throw new TypeCheckError(`unknown constant "${term.name}"`);
    term.levels.forEach(assertLevel);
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
      return this.host.recursor(decl, term.levels[0]!).type;
    }
    if (term.levels.length > 0) {
      throw new TypeCheckError(`"${term.name}" only eliminates into Prop and takes no universe level`);
    }
    return this.host.recursor(decl, 0).type;
  }

  /** Iota: a recursor applied to a constructor computes by that constructor's rule. */
  private iota(head: Const, args: readonly Term[]): Term | undefined {
    const decl = this.host.get(head.name);
    if (decl?.kind !== "rec") return undefined;
    const beforeIndices = decl.numParams + 1 + decl.numMinors;
    const majorIndex = beforeIndices + decl.numIndices;
    if (args.length <= majorIndex) return undefined;
    const level = decl.largeElim ? head.levels[0] : 0;
    if (level === undefined) return undefined;

    const [ctorHead, ctorArgs] = spine(this.whnf(args[majorIndex]!));
    if (ctorHead.kind !== "const") return undefined;
    const ctor = this.host.get(ctorHead.name);
    if (ctor?.kind !== "ctor" || ctor.inductive !== decl.inductive) return undefined;
    if (ctorArgs.length !== ctor.numParams + ctor.numFields) return undefined;

    const rule = this.host.recursor(decl, level).rules[ctor.index]!;
    return app(rule, ...args.slice(0, beforeIndices), ...ctorArgs.slice(ctor.numParams), ...args.slice(majorIndex + 1));
  }

  /** Makes a fresh hypothesis for the variable of a binder, named after it where possible. */
  private open(binder: Lam | Pi, ctx: Context): Local {
    const name = freshName(binder.name, (candidate) => ctx.some((entry) => entry.name === candidate));
    return { name, type: binder.type };
  }
}

function show(term: Term): string {
  return print(term);
}

/** Terms can be built by hand or come from JSON, so a universe level is not trusted to be a natural number. */
function assertLevel(level: number): void {
  if (!Number.isInteger(level) || level < 0) throw new TypeCheckError(`invalid universe level ${level}`);
}

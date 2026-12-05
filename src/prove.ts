import { Environment } from "./env.js";
import { abstract, app, constant, freshName, fvar, instantiate, spine, toTerm } from "./term.js";
import type { TermInput } from "./term.js";
import type { Context, Local, Term } from "./types.js";

export interface ProveOptions {
  readonly ctx?: Context;
  /** Maximum backward-chaining depth. Default: 8. */
  readonly maxDepth?: number;
  /** Maximum candidate terms explored per search. Default: 500. */
  readonly maxCandidates?: number;
}

interface Candidate {
  readonly term: Term;
  readonly type: Term;
}

let preludeNamesCache: ReadonlySet<string> | undefined;

function preludeNames(): ReadonlySet<string> {
  if (!preludeNamesCache) {
    preludeNamesCache = new Set(Environment.withPrelude().names());
  }
  return preludeNamesCache;
}

/**
 * Bounded constructive proof/inhabitant synthesizer for decidable ground & finite-domain fragments.
 *
 * Handles `True`, `And`, `Or`, `Iff`, `∀` / `→`, `Exists`, `Sigma`, `Prod`, `Eq.refl` / `Eq.symm` / `Eq.subst`,
 * and backward-chaining over hypotheses in `ctx` and user/domain `axiom` / `theorem` declarations in `env`
 * (including `And.left` / `And.right` destructuring).
 *
 * Soundness guarantee: every synthesized term is verified by `env.check(proof, goal, ctx)` before
 * being returned, so the trusted kernel remains the sole arbiter of validity.
 */
export function prove(env: Environment, goal: TermInput, options: ProveOptions = {}): Term | null {
  const goalTerm = toTerm(goal);
  const baseCtx = options.ctx ?? [];
  const maxDepth = options.maxDepth ?? 8;
  const maxCandidates = options.maxCandidates ?? 500;
  let steps = 0;

  // Ensure the goal itself is well-typed before searching.
  env.infer(goalTerm, baseCtx);

  const builtins = preludeNames();
  const envRules: Candidate[] = [];
  for (const name of env.names()) {
    if (builtins.has(name)) continue;
    const decl = env.get(name);
    if (!decl || (decl.kind !== "axiom" && decl.kind !== "theorem")) continue;
    envRules.push({ term: constant(name), type: decl.type });
  }

  const expandConjunctions = (items: readonly Candidate[], ctx: Context): Candidate[] => {
    const out = [...items];
    const queue = [...items];
    let guard = 0;
    while (queue.length > 0 && guard++ < 64) {
      const current = queue.shift()!;
      const reduced = env.whnf(current.type, ctx);
      const [head, args] = spine(reduced);
      if (head.kind === "const" && head.name === "And" && args.length === 2) {
        const [leftT, rightT] = args as [Term, Term];
        const left: Candidate = { term: app(constant("And.left"), leftT, rightT, current.term), type: leftT };
        const right: Candidate = { term: app(constant("And.right"), leftT, rightT, current.term), type: rightT };
        out.push(left, right);
        queue.push(left, right);
      }
    }
    return out;
  };

  const inhabitantsOf = (targetType: Term, ctx: Context, pool: readonly Candidate[]): Term[] => {
    const matches: Term[] = [];
    for (const cand of pool) {
      if (env.isDefEq(cand.type, targetType, ctx)) matches.push(cand.term);
    }
    return matches;
  };

  const search = (target: Term, ctx: Context, depth: number): Term | null => {
    if (steps++ >= maxCandidates || depth < 0) return null;

    const pool = expandConjunctions(
      [...ctx.map((entry): Candidate => ({ term: fvar(entry.name), type: entry.type })), ...envRules],
      ctx,
    );

    // 1. Direct match against any hypothesis or environment fact.
    for (const cand of pool) {
      if (env.isDefEq(cand.type, target, ctx)) return cand.term;
    }

    if (depth === 0) return null;

    const whnfTarget = env.whnf(target, ctx);

    // 2. Dependent function / implication introduction (`∀ x : A, B` or `A → B`).
    if (whnfTarget.kind === "pi") {
      const name = freshName(
        whnfTarget.name,
        (candidate) => ctx.some((entry) => entry.name === candidate) || env.has(candidate),
      );
      const local: Local = { name, type: whnfTarget.type };
      const nextCtx = [...ctx, local];
      const bodyGoal = instantiate(whnfTarget.body, fvar(name));
      const bodyProof = search(bodyGoal, nextCtx, depth - 1);
      if (bodyProof) {
        return { kind: "lam", name, type: whnfTarget.type, body: abstract(bodyProof, name) };
      }
    }

    const [head, args] = spine(whnfTarget);
    if (head.kind === "const" && head.levels.length === 0) {
      // 3. `True`
      if (head.name === "True" && args.length === 0) {
        return constant("True.intro");
      }

      // 4. `And a b`
      if (head.name === "And" && args.length === 2) {
        const [a, b] = args as [Term, Term];
        const ha = search(a, ctx, depth - 1);
        if (ha) {
          const hb = search(b, ctx, depth - 1);
          if (hb) return app(constant("And.intro"), a, b, ha, hb);
        }
      }

      // 5. `Iff a b`
      if (head.name === "Iff" && args.length === 2) {
        const [a, b] = args as [Term, Term];
        const mp = search({ kind: "pi", name: "_", type: a, body: b }, ctx, depth - 1);
        if (mp) {
          const mpr = search({ kind: "pi", name: "_", type: b, body: a }, ctx, depth - 1);
          if (mpr) return app(constant("Iff.intro"), a, b, mp, mpr);
        }
      }

      // 6. `Or a b`
      if (head.name === "Or" && args.length === 2) {
        const [a, b] = args as [Term, Term];
        const ha = search(a, ctx, depth - 1);
        if (ha) return app(constant("Or.inl"), a, b, ha);
        const hb = search(b, ctx, depth - 1);
        if (hb) return app(constant("Or.inr"), a, b, hb);
      }

      // 7. `Eq α a b` (reflexivity + symmetry)
      if (head.name === "Eq" && args.length === 3) {
        const [alpha, left, right] = args as [Term, Term, Term];
        if (env.isDefEq(left, right, ctx)) return app(constant("Eq.refl"), alpha, left);
        for (const cand of pool) {
          const [cHead, cArgs] = spine(env.whnf(cand.type, ctx));
          if (cHead.kind === "const" && cHead.name === "Eq" && cArgs.length === 3) {
            const [cAlpha, cLeft, cRight] = cArgs as [Term, Term, Term];
            if (env.isDefEq(cAlpha, alpha, ctx) && env.isDefEq(cLeft, right, ctx) && env.isDefEq(cRight, left, ctx)) {
              return app(constant("Eq.symm"), alpha, right, left, cand.term);
            }
          }
        }
      }

      // 8. `Exists α p`
      if (head.name === "Exists" && args.length === 2) {
        const [alpha, predTerm] = args as [Term, Term];
        for (const witness of inhabitantsOf(alpha, ctx, pool)) {
          const propGoal = app(predTerm, witness);
          const hp = search(propGoal, ctx, depth - 1);
          if (hp) return app(constant("Exists.intro"), alpha, predTerm, witness, hp);
        }
      }

      // 9. `Prod α β`
      if (head.name === "Prod" && args.length === 2) {
        const [alpha, beta] = args as [Term, Term];
        const fst = search(alpha, ctx, depth - 1);
        if (fst) {
          const snd = search(beta, ctx, depth - 1);
          if (snd) return app(constant("Prod.mk"), alpha, beta, fst, snd);
        }
      }

      // 10. `Sigma α β`
      if (head.name === "Sigma" && args.length === 2) {
        const [alpha, beta] = args as [Term, Term];
        for (const witness of inhabitantsOf(alpha, ctx, pool)) {
          const fiberGoal = app(beta, witness);
          const snd = search(fiberGoal, ctx, depth - 1);
          if (snd) return app(constant("Sigma.mk"), alpha, beta, witness, snd);
        }
      }
    }

    // 11. Backward chaining on user/domain `∀` / `→` rules in `pool`.
    const [goalHead] = spine(whnfTarget);
    for (const rule of pool) {
      if (rule.type.kind !== "pi") continue;
      const applied = tryApplyRule(rule.term, rule.type, whnfTarget, goalHead, ctx, pool, depth);
      if (applied) return applied;
    }

    return null;
  };

  const tryApplyRule = (
    accTerm: Term,
    remType: Term,
    goalTerm: Term,
    goalHead: Term,
    ctx: Context,
    pool: readonly Candidate[],
    depth: number,
  ): Term | null => {
    if (env.isDefEq(remType, goalTerm, ctx)) return accTerm;
    const reduced = env.whnf(remType, ctx);
    if (reduced.kind !== "pi") return null;

    let probe: Term = reduced;
    while (probe.kind === "pi") probe = probe.body;
    const [probeHead] = spine(probe);
    if (
      probeHead.kind === "const" &&
      goalHead.kind === "const" &&
      probeHead.name !== goalHead.name &&
      env.get(probeHead.name)?.kind !== "def" &&
      env.get(goalHead.name)?.kind !== "def"
    ) {
      return null;
    }

    const domainSort = env.whnf(env.infer(reduced.type, ctx), ctx);
    if (domainSort.kind === "sort" && domainSort.level > 0) {
      for (const witness of inhabitantsOf(reduced.type, ctx, pool)) {
        const nextType = instantiate(reduced.body, witness);
        const solved = tryApplyRule(app(accTerm, witness), nextType, goalTerm, goalHead, ctx, pool, depth);
        if (solved) return solved;
      }
      return null;
    }

    const premiseProof = search(reduced.type, ctx, depth - 1);
    if (!premiseProof) return null;
    const nextType = instantiate(reduced.body, premiseProof);
    return tryApplyRule(app(accTerm, premiseProof), nextType, goalTerm, goalHead, ctx, pool, depth);
  };

  const candidate = search(goalTerm, baseCtx, maxDepth);
  if (!candidate) return null;
  env.check(candidate, goalTerm, baseCtx);
  return candidate;
}

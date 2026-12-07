/**
 * @file Bounded proof search that builds candidate proof terms by goal-directed
 * introduction rules and backward chaining, then hands the result to the kernel
 * (`env.check`) so the search itself never has to be trusted.
 */
import { Environment } from "./env.js";
import { abstract, app, constant, constants, equals, freeVars, freshName, fvar, instantiate, spine, toTerm } from "./term.js";
import type { TermInput } from "./term.js";
import type { Context, Declaration, Local, Term } from "./types.js";

/** Search limits and starting context for {@link prove}. */
export interface ProveOptions {
  /**
   * Local hypotheses available to the search. The goal is type-checked in this
   * context, and the final proof is checked against it. Default: empty.
   */
  readonly ctx?: Context;
  /**
   * Maximum goal-decomposition depth: each introduction step or rule premise
   * consumes one level, and at depth 0 only direct matches against hypotheses
   * and environment facts are tried. Default: 8.
   */
  readonly maxDepth?: number;
  /**
   * Maximum number of subgoal and witness attempts for the whole `prove` call;
   * the counter is shared across all branches. Default: 500.
   */
  readonly maxCandidates?: number;
}

interface Candidate {
  readonly term: Term;
  readonly type: Term;
}

let referencePrelude: Environment | undefined;

function getReferencePrelude(): Environment {
  if (!referencePrelude) {
    referencePrelude = Environment.withPrelude();
  }
  return referencePrelude;
}

function matchesPreludeDecl(env: Environment, name: string, active: Set<string> = new Set()): boolean {
  if (active.has(name)) return true;
  const ref = getReferencePrelude().get(name);
  if (!ref) return false;
  const actual = env.get(name);
  if (!actual || actual.kind !== ref.kind) return false;
  active.add(name);
  try {
    if (ref.kind === "rec" && actual.kind === "rec") {
      return (
        actual.inductive === ref.inductive &&
        actual.largeElim === ref.largeElim &&
        actual.numParams === ref.numParams &&
        actual.numIndices === ref.numIndices &&
        actual.numMinors === ref.numMinors &&
        matchesPreludeDecl(env, ref.inductive, active)
      );
    }
    if (ref.kind !== "rec" && actual.kind !== "rec") {
      if (!equals(actual.type, ref.type)) return false;
      for (const dep of constants(ref.type)) {
        if (dep !== name && !matchesPreludeDecl(env, dep, active)) return false;
      }
    }
    if (ref.kind === "ctor" && actual.kind === "ctor") {
      return (
        actual.inductive === ref.inductive &&
        actual.numParams === ref.numParams &&
        actual.numFields === ref.numFields &&
        matchesPreludeDecl(env, ref.inductive, active)
      );
    }
    if (ref.kind === "def" && actual.kind === "def") {
      if (!equals(actual.value, ref.value)) return false;
      for (const dep of constants(ref.value)) {
        if (dep !== name && !matchesPreludeDecl(env, dep, active)) return false;
      }
      return true;
    }
    if (ref.kind === "inductive" && actual.kind === "inductive") {
      return (
        actual.numParams === ref.numParams &&
        actual.numIndices === ref.numIndices &&
        actual.level === ref.level &&
        actual.ctors.length === ref.ctors.length &&
        actual.ctors.every((c, i) => c === ref.ctors[i] && matchesPreludeDecl(env, c, active))
      );
    }
    return true;
  } finally {
    active.delete(name);
  }
}

function hasPreludeBundle(env: Environment, names: readonly string[]): boolean {
  return names.every((n) => matchesPreludeDecl(env, n));
}

/**
 * Bounded constructive proof/inhabitant synthesizer for decidable ground & finite-domain fragments.
 *
 * Handles `True`, `And`, `Or`, `Iff`, `∀` / `→`, `Exists`, `Sigma`, `Prod`, `Eq.refl` / `Eq.symm`,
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
  if (typeof maxDepth !== "number" || !Number.isSafeInteger(maxDepth) || maxDepth < 0) {
    throw new RangeError("maxDepth must be a non-negative safe integer");
  }
  if (typeof maxCandidates !== "number" || !Number.isSafeInteger(maxCandidates) || maxCandidates < 0) {
    throw new RangeError("maxCandidates must be a non-negative safe integer");
  }

  let steps = 0;

  // Ensure the goal and context are well-typed before searching.
  env.infer(goalTerm, baseCtx);

  const hasTrue = hasPreludeBundle(env, ["True", "True.intro"]);
  const hasAnd = hasPreludeBundle(env, ["And", "And.intro"]);
  const hasAndProj = hasPreludeBundle(env, ["And", "And.left", "And.right"]);
  const hasIff = hasPreludeBundle(env, ["Iff", "Iff.intro"]);
  const hasOr = hasPreludeBundle(env, ["Or", "Or.inl", "Or.inr"]);
  const hasEqRefl = hasPreludeBundle(env, ["Eq", "Eq.refl"]);
  const hasEqSymm = hasPreludeBundle(env, ["Eq", "Eq.symm"]);
  const hasExists = hasPreludeBundle(env, ["Exists", "Exists.intro"]);
  const hasProd = hasPreludeBundle(env, ["Prod", "Prod.mk"]);
  const hasSigma = hasPreludeBundle(env, ["Sigma", "Sigma.mk"]);

  const envRules: Candidate[] = [];
  for (const name of env.names()) {
    if (matchesPreludeDecl(env, name)) continue;
    const decl: Declaration | undefined = env.get(name);
    if (!decl || (decl.kind !== "axiom" && decl.kind !== "theorem")) continue;
    envRules.push({ term: constant(name), type: decl.type });
  }

  const expandConjunctions = (items: readonly Candidate[], ctx: Context): Candidate[] => {
    if (!hasAndProj) return [...items];
    const out = [...items];
    const queue = [...items];
    let headIdx = 0;
    let guard = 0;
    while (headIdx < queue.length && guard++ < 64) {
      const current = queue[headIdx++]!;
      const reduced = env.whnf(current.type, ctx);
      const [head, args] = spine(reduced);
      if (head.kind === "const" && head.name === "And" && head.levels.length === 0 && args.length === 2) {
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
      if (steps >= maxCandidates) break;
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
      const bodyFree = freeVars(whnfTarget.body);
      const name = freshName(
        whnfTarget.name,
        (candidate) =>
          bodyFree.has(candidate) || ctx.some((entry) => entry.name === candidate) || env.has(candidate),
      );
      const local: Local = { name, type: whnfTarget.type };
      const nextCtx = [...ctx, local];
      const bodyGoal = instantiate(whnfTarget.body, fvar(name));
      const bodyProof = search(bodyGoal, nextCtx, depth - 1);
      if (bodyProof) {
        return toTerm({ kind: "lam", name, type: whnfTarget.type, body: abstract(bodyProof, name) });
      }
    }

    const [head, args] = spine(whnfTarget);
    if (head.kind === "const" && head.levels.length === 0) {
      // 3. `True`
      if (hasTrue && head.name === "True" && args.length === 0) {
        return constant("True.intro");
      }

      // 4. `And a b`
      if (hasAnd && head.name === "And" && args.length === 2) {
        const [a, b] = args as [Term, Term];
        const ha = search(a, ctx, depth - 1);
        if (ha) {
          const hb = search(b, ctx, depth - 1);
          if (hb) return app(constant("And.intro"), a, b, ha, hb);
        }
      }

      // 5. `Iff a b`
      if (hasIff && head.name === "Iff" && args.length === 2) {
        const [a, b] = args as [Term, Term];
        const mp = search(toTerm({ kind: "pi", name: "_", type: a, body: b }), ctx, depth - 1);
        if (mp) {
          const mpr = search(toTerm({ kind: "pi", name: "_", type: b, body: a }), ctx, depth - 1);
          if (mpr) return app(constant("Iff.intro"), a, b, mp, mpr);
        }
      }

      // 6. `Or a b`
      if (hasOr && head.name === "Or" && args.length === 2) {
        const [a, b] = args as [Term, Term];
        const ha = search(a, ctx, depth - 1);
        if (ha) return app(constant("Or.inl"), a, b, ha);
        const hb = search(b, ctx, depth - 1);
        if (hb) return app(constant("Or.inr"), a, b, hb);
      }

      // 7. `Eq α a b` (reflexivity + symmetry)
      if (head.name === "Eq" && args.length === 3) {
        const [alpha, left, right] = args as [Term, Term, Term];
        if (hasEqRefl && env.isDefEq(left, right, ctx)) return app(constant("Eq.refl"), alpha, left);
        if (hasEqSymm) {
          for (const cand of pool) {
            if (steps >= maxCandidates) break;
            const [cHead, cArgs] = spine(env.whnf(cand.type, ctx));
            if (cHead.kind === "const" && cHead.name === "Eq" && cHead.levels.length === 0 && cArgs.length === 3) {
              const [cAlpha, cLeft, cRight] = cArgs as [Term, Term, Term];
              if (
                env.isDefEq(cAlpha, alpha, ctx) &&
                env.isDefEq(cLeft, right, ctx) &&
                env.isDefEq(cRight, left, ctx)
              ) {
                return app(constant("Eq.symm"), alpha, right, left, cand.term);
              }
            }
          }
        }
      }

      // 8. `Exists α p`
      if (hasExists && head.name === "Exists" && args.length === 2) {
        const [alpha, predTerm] = args as [Term, Term];
        for (const witness of inhabitantsOf(alpha, ctx, pool)) {
          if (steps >= maxCandidates) return null;
          const propGoal = app(predTerm, witness);
          const hp = search(propGoal, ctx, depth - 1);
          if (hp) return app(constant("Exists.intro"), alpha, predTerm, witness, hp);
        }
      }

      // 9. `Prod α β`
      if (hasProd && head.name === "Prod" && args.length === 2) {
        const [alpha, beta] = args as [Term, Term];
        const fst = search(alpha, ctx, depth - 1);
        if (fst) {
          const snd = search(beta, ctx, depth - 1);
          if (snd) return app(constant("Prod.mk"), alpha, beta, fst, snd);
        }
      }

      // 10. `Sigma α β`
      if (hasSigma && head.name === "Sigma" && args.length === 2) {
        const [alpha, beta] = args as [Term, Term];
        for (const witness of inhabitantsOf(alpha, ctx, pool)) {
          if (steps >= maxCandidates) return null;
          const fiberGoal = app(beta, witness);
          const snd = search(fiberGoal, ctx, depth - 1);
          if (snd) return app(constant("Sigma.mk"), alpha, beta, witness, snd);
        }
      }
    }

    // 11. Backward chaining on user/domain `∀` / `→` rules in `pool`.
    const [goalHead] = spine(whnfTarget);
    for (const rule of pool) {
      if (steps >= maxCandidates) return null;
      if (rule.type.kind !== "pi") continue;
      const applied = tryApplyRule(rule.term, rule.type, whnfTarget, goalHead, ctx, pool, depth);
      if (applied) return applied;
    }

    return null;
  };

  const tryApplyRule = (
    accTerm: Term,
    remType: Term,
    goalTarget: Term,
    goalHead: Term,
    ctx: Context,
    pool: readonly Candidate[],
    depth: number,
  ): Term | null => {
    if (steps >= maxCandidates) return null;
    if (env.isDefEq(remType, goalTarget, ctx)) return accTerm;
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
        if (steps++ >= maxCandidates) return null;
        const nextType = instantiate(reduced.body, witness);
        const solved = tryApplyRule(app(accTerm, witness), nextType, goalTarget, goalHead, ctx, pool, depth);
        if (solved) return solved;
      }
      return null;
    }

    const premiseProof = search(reduced.type, ctx, depth - 1);
    if (!premiseProof) return null;
    const nextType = instantiate(reduced.body, premiseProof);
    return tryApplyRule(app(accTerm, premiseProof), nextType, goalTarget, goalHead, ctx, pool, depth);
  };

  const candidate = search(goalTerm, baseCtx, maxDepth);
  if (!candidate) return null;
  env.check(candidate, goalTerm, baseCtx);
  return candidate;
}

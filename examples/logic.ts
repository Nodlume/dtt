/**
 * Propositional logic tautologies proved constructively as explicit proof terms.
 * Paired with `logic.lean`.
 */
import {
  And,
  Environment,
  False,
  Iff,
  Or,
  Prop,
  True,
  and,
  app,
  arrow,
  iff,
  lam,
  not,
  or,
  print,
} from "../src/index.js";

/** Environment created from the library prelude; every theorem in this file is registered in it. */
export const env = Environment.withPrelude();

/**
 * Propositional variable declared as an axiom of type `Prop`. The theorems
 * below are stated over the fixed names `P`, `Q` and `R` rather than taking
 * the propositions as binders.
 */
export const P = env.axiom("P", Prop);
/** Second propositional variable, declared as an axiom of type `Prop`. */
export const Q = env.axiom("Q", Prop);
/** Third propositional variable, used as the final conclusion in `syllogism`. */
export const R = env.axiom("R", Prop);

/** From `hp : P` and `hpq : P → Q`, derives `Q` by applying the implication to `hp`. */
export const modus_ponens = env.theorem(
  "modus_ponens",
  [
    ["hp", P],
    ["hpq", arrow(P, Q)],
  ],
  Q,
  (hp, hpq) => app(hpq, hp),
);

/**
 * Chains `P → Q` and `Q → R` to reach `R`. Takes `hp : P` as a third
 * hypothesis instead of concluding `P → R`, so the proof is two nested
 * applications.
 */
export const syllogism = env.theorem(
  "syllogism",
  [
    ["hpq", arrow(P, Q)],
    ["hqr", arrow(Q, R)],
    ["hp", P],
  ],
  R,
  (hpq, hqr, hp) => app(hqr, app(hpq, hp)),
);

/**
 * Pairs `hp : P` and `hq : Q` into `P ∧ Q`. `And.intro` receives both
 * propositions explicitly before the proofs, as do the `And`, `Or`, `Iff` and
 * `False` rules used throughout this file.
 */
export const and_intro = env.theorem(
  "and_intro",
  [
    ["hp", P],
    ["hq", Q],
  ],
  and(P, Q),
  (hp, hq) => And.intro(P, Q, hp, hq),
);

/**
 * Projects `P` out of `h : P ∧ Q`. The right projection, `And.right`, is not
 * stated as its own theorem here; it appears inside `and_comm` and
 * `and_comm_iff`.
 */
export const and_left = env.theorem(
  "and_left",
  [["h", and(P, Q)]],
  P,
  (h) => And.left(P, Q, h),
);

/** Injects `hp : P` into `P ∨ Q` as the left disjunct. */
export const or_inl = env.theorem(
  "or_inl",
  [["hp", P]],
  or(P, Q),
  (hp) => Or.inl(P, Q, hp),
);

/**
 * Proves `True` by its introduction rule. Uses the hypothesis-free
 * `theorem(name, type, proof)` form, passing a proof term directly instead of
 * a binder list and callback.
 */
export const true_trivial = env.theorem("true_trivial", True, True.intro);

/**
 * Derives `P` from `h : False`. `False.elim` takes the target proposition as
 * an argument, so `P` here could be replaced by any other `Prop`.
 */
export const ex_falso = env.theorem(
  "ex_falso",
  [["h", False]],
  P,
  (h) => False.elim(P, h),
);

/** Turns `h : P ∧ Q` into `Q ∧ P` by projecting both components and re-pairing them in swapped order. */
export const and_comm = env.theorem(
  "and_comm",
  [["h", and(P, Q)]],
  and(Q, P),
  (h) => And.intro(Q, P, And.right(P, Q, h), And.left(P, Q, h)),
);

/**
 * Turns `h : P ∨ Q` into `Q ∨ P` by case analysis. `Or.elim` takes the result
 * proposition `Q ∨ P` plus one lambda per disjunct, and each lambda re-injects
 * its proof on the opposite side.
 */
export const or_comm = env.theorem(
  "or_comm",
  [["h", or(P, Q)]],
  or(Q, P),
  (h) =>
    Or.elim(
      P,
      Q,
      or(Q, P),
      h,
      lam("hp", P, (hp) => Or.inr(Q, P, hp)),
      lam("hq", Q, (hq) => Or.inl(Q, P, hq)),
    ),
);

/**
 * From `hpq : P → Q` and `hnq : ¬Q`, proves `¬P` by returning a lambda over
 * `hp : P`. Inside it, `hnq` is applied like a function to the derived proof
 * of `Q`, so negation is used here as an implication.
 */
export const contrapositive = env.theorem(
  "contrapositive",
  [
    ["hpq", arrow(P, Q)],
    ["hnq", not(Q)],
  ],
  not(P),
  (hpq, hnq) => lam("hp", P, (hp) => app(hnq, app(hpq, hp))),
);

/**
 * Proves `¬¬P` from `hp : P` by applying the assumed refutation `hnp : ¬P` to
 * `hp`. The converse, double-negation elimination, is not stated in this file.
 */
export const not_not_intro = env.theorem(
  "not_not_intro",
  [["hp", P]],
  not(not(P)),
  (hp) => lam("hnp", not(P), (hnp) => app(hnp, hp)),
);

/**
 * States `P ∧ Q ↔ Q ∧ P` with no hypotheses, giving `Iff.intro` one explicit
 * lambda per direction. Each lambda repeats the `and_comm` proof body inline
 * rather than referring to the `and_comm` theorem.
 */
export const and_comm_iff = env.theorem(
  "and_comm_iff",
  iff(and(P, Q), and(Q, P)),
  Iff.intro(
    and(P, Q),
    and(Q, P),
    lam("h", and(P, Q), (h) => And.intro(Q, P, And.right(P, Q, h), And.left(P, Q, h))),
    lam("h", and(Q, P), (h) => And.intro(P, Q, And.right(Q, P, h), And.left(Q, P, h))),
  ),
);

/**
 * `term : type` strings for `modus_ponens` and `and_comm_iff`, with each type
 * looked up by `env.typeOf` and both sides rendered by `print`. Covers two of
 * the twelve theorems in this file.
 */
export const checks = [
  `${print(modus_ponens)} : ${print(env.typeOf(modus_ponens))}`,
  `${print(and_comm_iff)} : ${print(env.typeOf(and_comm_iff))}`,
];

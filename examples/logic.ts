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

export const env = Environment.withPrelude();

export const P = env.axiom("P", Prop);
export const Q = env.axiom("Q", Prop);
export const R = env.axiom("R", Prop);

export const modus_ponens = env.theorem(
  "modus_ponens",
  [
    ["hp", P],
    ["hpq", arrow(P, Q)],
  ],
  Q,
  (hp, hpq) => app(hpq, hp),
);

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

export const and_intro = env.theorem(
  "and_intro",
  [
    ["hp", P],
    ["hq", Q],
  ],
  and(P, Q),
  (hp, hq) => And.intro(P, Q, hp, hq),
);

export const and_left = env.theorem(
  "and_left",
  [["h", and(P, Q)]],
  P,
  (h) => And.left(P, Q, h),
);

export const or_inl = env.theorem(
  "or_inl",
  [["hp", P]],
  or(P, Q),
  (hp) => Or.inl(P, Q, hp),
);

export const true_trivial = env.theorem("true_trivial", True, True.intro);

export const ex_falso = env.theorem(
  "ex_falso",
  [["h", False]],
  P,
  (h) => False.elim(P, h),
);

export const and_comm = env.theorem(
  "and_comm",
  [["h", and(P, Q)]],
  and(Q, P),
  (h) => And.intro(Q, P, And.right(P, Q, h), And.left(P, Q, h)),
);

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

export const contrapositive = env.theorem(
  "contrapositive",
  [
    ["hpq", arrow(P, Q)],
    ["hnq", not(Q)],
  ],
  not(P),
  (hpq, hnq) => lam("hp", P, (hp) => app(hnq, app(hpq, hp))),
);

export const not_not_intro = env.theorem(
  "not_not_intro",
  [["hp", P]],
  not(not(P)),
  (hp) => lam("hnp", not(P), (hnp) => app(hnp, hp)),
);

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

export const checks = [
  `${print(modus_ponens)} : ${print(env.typeOf(modus_ponens))}`,
  `${print(and_comm_iff)} : ${print(env.typeOf(and_comm_iff))}`,
];

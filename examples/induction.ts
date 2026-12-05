/**
 * Proofs by `Nat.rec` induction (`zero_add`, `succ_add`, `add_comm`), constructor distinctness
 * via large elimination (`zero_ne_succ`), and an indexed inductive predicate (`Le`).
 * Paired with `induction.lean`.
 */
import {
  Environment,
  Eq,
  False,
  Nat,
  Prop,
  True,
  congrArg,
  ctor,
  forall,
  fun,
  lam,
  nat,
  neq,
  print,
} from "../src/index.js";

export const env = Environment.withPrelude();

export const nat_refl = env.theorem(
  "nat_refl",
  forall([["n", Nat]], (n) => Eq(Nat, n, n)),
  lam("n", Nat, (n) => Eq.refl(Nat, n)),
);

// 0 + n = n requires induction (`Nat.rec(0)`) because `Nat.add` recurses on its second argument.
export const zero_add = env.theorem(
  "zero_add",
  [["n", Nat]],
  (n) => Eq(Nat, Nat.add(nat(0), n), n),
  (n) =>
    Nat.rec(0)(
      lam("k", Nat, (k) => Eq(Nat, Nat.add(nat(0), k), k)),
      Eq.refl(Nat, nat(0)),
      fun(
        [
          ["k", Nat],
          ["ih", (k) => Eq(Nat, Nat.add(nat(0), k), k)],
        ],
        (k, ih) => congrArg(Nat, Nat, Nat.add(nat(0), k), k, Nat.succ, ih),
      ),
      n,
    ),
);

export const succ_add = env.theorem(
  "succ_add",
  [
    ["n", Nat],
    ["m", Nat],
  ],
  (n, m) => Eq(Nat, Nat.add(Nat.succ(n), m), Nat.succ(Nat.add(n, m))),
  (n, m) =>
    Nat.rec(0)(
      lam("k", Nat, (k) => Eq(Nat, Nat.add(Nat.succ(n), k), Nat.succ(Nat.add(n, k)))),
      Eq.refl(Nat, Nat.succ(n)),
      fun(
        [
          ["k", Nat],
          ["ih", (k) => Eq(Nat, Nat.add(Nat.succ(n), k), Nat.succ(Nat.add(n, k)))],
        ],
        (k, ih) => congrArg(Nat, Nat, Nat.add(Nat.succ(n), k), Nat.succ(Nat.add(n, k)), Nat.succ, ih),
      ),
      m,
    ),
);

export const add_comm = env.theorem(
  "add_comm",
  [
    ["n", Nat],
    ["m", Nat],
  ],
  (n, m) => Eq(Nat, Nat.add(n, m), Nat.add(m, n)),
  (n, m) =>
    Nat.rec(0)(
      lam("k", Nat, (k) => Eq(Nat, Nat.add(n, k), Nat.add(k, n))),
      Eq.symm(Nat, Nat.add(nat(0), n), n, zero_add(n)),
      fun(
        [
          ["k", Nat],
          ["ih", (k) => Eq(Nat, Nat.add(n, k), Nat.add(k, n))],
        ],
        (k, ih) =>
          Eq.trans(
            Nat,
            Nat.succ(Nat.add(n, k)),
            Nat.succ(Nat.add(k, n)),
            Nat.add(Nat.succ(k), n),
            congrArg(Nat, Nat, Nat.add(n, k), Nat.add(k, n), Nat.succ, ih),
            Eq.symm(Nat, Nat.add(Nat.succ(k), n), Nat.succ(Nat.add(k, n)), succ_add(k, n)),
          ),
      ),
      m,
    ),
);

// Large elimination (`Nat.rec(1)`) computes a proposition from data, proving constructor distinctness.
export const is_zero = env.def(
  "is_zero",
  [["n", Nat]],
  Prop,
  (n) =>
    Nat.rec(1)(
      lam("_", Nat, () => Prop),
      True,
      fun(
        [
          ["_", Nat],
          ["_", Prop],
        ],
        () => False,
      ),
      n,
    ),
);

export const zero_ne_succ = env.theorem(
  "zero_ne_succ",
  [["n", Nat]],
  (n) => neq(Nat, nat(0), Nat.succ(n)),
  (n) =>
    lam("h", Eq(Nat, nat(0), Nat.succ(n)), (h) =>
      Eq.subst(Nat, is_zero, nat(0), Nat.succ(n), h, True.intro),
    ),
);

// User-defined indexed inductive predicate `Le (n : Nat) : Nat -> Prop` and induction over derivations.
export const Le = env.inductive({
  name: "Le",
  universe: Prop,
  params: [["n", Nat]],
  indices: [["_", Nat]],
  ctors: (Self, n) => ({
    refl: { result: Self(n, n) },
    step: ctor(
      [
        ["m", Nat],
        ["h", (m) => Self(n, m)],
      ],
      (m) => Self(n, Nat.succ(m)),
    ),
  }),
});

export const le_two_four = env.theorem(
  "le_two_four",
  Le(nat(2), nat(4)),
  Le.step(nat(2), nat(3), Le.step(nat(2), nat(2), Le.refl(nat(2)))),
);

export const le_trans = env.theorem(
  "le_trans",
  [
    ["a", Nat],
    ["b", Nat],
    ["c", Nat],
    ["h₁", (a, b) => Le(a, b)],
    ["h₂", (_a, b, c) => Le(b, c)],
  ],
  (a, _b, c) => Le(a, c),
  (a, b, c, h1, h2) =>
    Le.rec(
      b,
      fun(
        [
          ["k", Nat],
          ["_", (k) => Le(b, k)],
        ],
        (k) => Le(a, k),
      ),
      h1,
      fun(
        [
          ["m", Nat],
          ["_", (m) => Le(b, m)],
          ["ih", (m) => Le(a, m)],
        ],
        (m, _hbm, ih) => Le.step(a, m, ih),
      ),
      c,
      h2,
    ),
);

export const checks = [
  `${print(Nat.rec(0))} : ${print(env.typeOf(Nat.rec(0)))}`,
  `${print(Le.rec)} : ${print(env.typeOf(Le.rec))}`,
];

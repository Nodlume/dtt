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

/** Prelude-seeded environment that holds every declaration in this file, so later proofs can cite earlier ones. */
export const env = Environment.withPrelude();

/**
 * `∀ n : Nat, n = n`, proved directly by `Eq.refl`. This one passes a complete `forall` type and `lam`
 * proof term to `env.theorem`. The other theorems with arguments pass a binder list plus type and proof callbacks.
 */
export const nat_refl = env.theorem(
  "nat_refl",
  forall([["n", Nat]], (n) => Eq(Nat, n, n)),
  lam("n", Nat, (n) => Eq.refl(Nat, n)),
);

// 0 + n = n requires induction (`Nat.rec(0)`) because `Nat.add` recurses on its second argument.
/**
 * `0 + n = n` by induction on `n`. The base case `0 + 0 = 0` is closed by `Eq.refl`. The step lifts
 * the hypothesis `0 + k = k` through `Nat.succ` with `congrArg`, giving `succ (0 + k) = succ k`,
 * which the checker must accept as the motive at `succ k`.
 */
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

/**
 * `succ n + m = succ (n + m)` by induction on `m`, with `n` held fixed. The base case is
 * `Eq.refl(Nat, succ n)`, and the step applies `congrArg` with `Nat.succ` to the hypothesis.
 * `add_comm` uses it as a lemma.
 */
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

/**
 * `n + m = m + n` by induction on `m`. Calling the earlier theorems applies them as lemmas. The base case
 * is the symmetric form of `zero_add(n)`. The step uses `Eq.trans` to chain `succ (n + k) = succ (k + n)`
 * (from the hypothesis via `congrArg`) with the reversed `succ_add(k, n)`.
 */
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
/**
 * Maps `0` to `True` and every successor to `False`. The motive returns `Prop` itself rather than
 * a proof, which is why it uses `Nat.rec(1)` instead of the `Nat.rec(0)` appearing in the induction proofs.
 */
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

/**
 * `0 ≠ succ n`. Given `h : 0 = succ n`, `Eq.subst` with motive `is_zero` transports `True.intro`
 * (a proof of `is_zero 0`) to a proof of `is_zero (succ n)`, which reduces to `False`.
 */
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
/**
 * `Le n m` (n ≤ m). The lower bound `n` is a parameter fixed across both constructors. The upper bound
 * is an index that `step` changes: `refl : Le n n` and `step : (m : Nat) → Le n m → Le n (succ m)`.
 */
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

/** `2 ≤ 4` as an explicit derivation: `Le.refl(2)` followed by two `Le.step` applications (2 → 3 → 4). */
export const le_two_four = env.theorem(
  "le_two_four",
  Le(nat(2), nat(4)),
  Le.step(nat(2), nat(3), Le.step(nat(2), nat(2), Le.refl(nat(2)))),
);

/**
 * Transitivity: `a ≤ b → b ≤ c → a ≤ c`, by induction on the derivation `h₂ : Le b c`, not on a number.
 * `Le.rec` takes the parameter `b`, a motive `Le a k` over the index `k` that ignores the proof, the `refl`
 * case `h₁`, a `step` case that extends the hypothesis by one `Le.step`, and finally the index `c` and `h₂`.
 */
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

/**
 * `term : type` strings for `Nat.rec(0)` and the generated `Le.rec`. Each type is computed by
 * `env.typeOf` when the module loads, so the recursor signatures can be read off directly.
 */
export const checks = [
  `${print(Nat.rec(0))} : ${print(env.typeOf(Nat.rec(0)))}`,
  `${print(Le.rec)} : ${print(env.typeOf(Le.rec))}`,
];

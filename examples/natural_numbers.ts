/**
 * Natural number constructors, numerals, recursion, and computational equalities (`Eq.refl`).
 * Paired with `natural_numbers.lean`.
 */
import { Environment, Eq, Nat, nat, print } from "../src/index.js";
import type { TermInput } from "../src/index.js";

/**
 * Prelude-backed environment that every theorem in this file is declared in,
 * and that `checkTerm` and `reduceTerm` use for type inference and normalization.
 */
export const env = Environment.withPrelude();

const checkTerm = (term: TermInput): string => `${print(term)} : ${print(env.infer(term))}`;
const reduceTerm = (term: TermInput): string => print(env.normalize(term));

/** `0 = 0` in `Nat`, proved by `Eq.refl` on the numeral `nat(0)`. */
export const zero_eq_zero = env.theorem("zero_eq_zero", Eq(Nat, nat(0), nat(0)), Eq.refl(Nat, nat(0)));

/** `1 = 1` in `Nat`, proved by `Eq.refl` on the numeral `nat(1)`. */
export const one_eq_one = env.theorem("one_eq_one", Eq(Nat, nat(1), nat(1)), Eq.refl(Nat, nat(1)));

// Closed arithmetic equations hold definitionally: both sides normalize to the same numeral.
/**
 * `2 + 2 = 4`. The proof is `Eq.refl` at the right-hand side `nat(4)` with no
 * rewriting of the left side, so acceptance relies on `Nat.add(nat(2), nat(2))`
 * reducing to `nat(4)`.
 */
export const two_add_two = env.theorem(
  "two_add_two",
  Eq(Nat, Nat.add(nat(2), nat(2)), nat(4)),
  Eq.refl(Nat, nat(4)),
);

/**
 * `3 * 4 = 12`, proved the same way as `two_add_two`: `Eq.refl` at `nat(12)`,
 * relying on `Nat.mul(nat(3), nat(4))` reducing to that numeral.
 */
export const three_mul_four = env.theorem(
  "three_mul_four",
  Eq(Nat, Nat.mul(nat(3), nat(4)), nat(12)),
  Eq.refl(Nat, nat(12)),
);

// Because Nat.add recurses on its second argument, n + 0 and n + succ m reduce immediately for arbitrary n.
/**
 * `∀ n : Nat, n + 0 = n`, proved by `Eq.refl` on the bound variable `n` itself,
 * with no induction on `n`.
 */
export const add_zero = env.theorem(
  "add_zero",
  [["n", Nat]],
  (n) => Eq(Nat, Nat.add(n, nat(0)), n),
  (n) => Eq.refl(Nat, n),
);

/**
 * `∀ n m : Nat, n + succ m = succ (n + m)`, the successor step of `Nat.add`,
 * also closed by `Eq.refl` (at `succ (n + m)`) with no induction on either variable.
 */
export const add_succ = env.theorem(
  "add_succ",
  [
    ["n", Nat],
    ["m", Nat],
  ],
  (n, m) => Eq(Nat, Nat.add(n, Nat.succ(m)), Nat.succ(Nat.add(n, m))),
  (n, m) => Eq.refl(Nat, Nat.succ(Nat.add(n, m))),
);

/**
 * Printed results computed when the module loads, in order: `term : type`
 * strings from `checkTerm` for `Nat.zero`, the unapplied `Nat.succ` constructor,
 * and two built from constructors; then the normal forms from `reduceTerm` of
 * `2 + 2`, `3 * 4`, and `Nat.pred(nat(5))`.
 */
export const outputs = [
  checkTerm(Nat.zero),
  checkTerm(Nat.succ),
  checkTerm(Nat.succ(Nat.succ(Nat.zero))),
  reduceTerm(Nat.add(nat(2), nat(2))),
  reduceTerm(Nat.mul(nat(3), nat(4))),
  reduceTerm(Nat.pred(nat(5))),
];

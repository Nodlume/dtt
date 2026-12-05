/**
 * Natural number constructors, numerals, recursion, and computational equalities (`Eq.refl`).
 * Paired with `natural_numbers.lean`.
 */
import { Environment, Eq, Nat, nat, print } from "../src/index.js";
import type { TermInput } from "../src/index.js";

export const env = Environment.withPrelude();

const checkTerm = (term: TermInput): string => `${print(term)} : ${print(env.infer(term))}`;
const reduceTerm = (term: TermInput): string => print(env.normalize(term));

export const zero_eq_zero = env.theorem("zero_eq_zero", Eq(Nat, nat(0), nat(0)), Eq.refl(Nat, nat(0)));

export const one_eq_one = env.theorem("one_eq_one", Eq(Nat, nat(1), nat(1)), Eq.refl(Nat, nat(1)));

// Closed arithmetic equations hold definitionally: both sides normalize to the same numeral.
export const two_add_two = env.theorem(
  "two_add_two",
  Eq(Nat, Nat.add(nat(2), nat(2)), nat(4)),
  Eq.refl(Nat, nat(4)),
);

export const three_mul_four = env.theorem(
  "three_mul_four",
  Eq(Nat, Nat.mul(nat(3), nat(4)), nat(12)),
  Eq.refl(Nat, nat(12)),
);

// Because Nat.add recurses on its second argument, n + 0 and n + succ m reduce immediately for arbitrary n.
export const add_zero = env.theorem(
  "add_zero",
  [["n", Nat]],
  (n) => Eq(Nat, Nat.add(n, nat(0)), n),
  (n) => Eq.refl(Nat, n),
);

export const add_succ = env.theorem(
  "add_succ",
  [
    ["n", Nat],
    ["m", Nat],
  ],
  (n, m) => Eq(Nat, Nat.add(n, Nat.succ(m)), Nat.succ(Nat.add(n, m))),
  (n, m) => Eq.refl(Nat, Nat.succ(Nat.add(n, m))),
);

export const outputs = [
  checkTerm(Nat.zero),
  checkTerm(Nat.succ),
  checkTerm(Nat.succ(Nat.succ(Nat.zero))),
  reduceTerm(Nat.add(nat(2), nat(2))),
  reduceTerm(Nat.mul(nat(3), nat(4))),
  reduceTerm(Nat.pred(nat(5))),
];

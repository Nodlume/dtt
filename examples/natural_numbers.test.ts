import { describe, expect, it } from "vitest";
import { Eq, Nat, TypeCheckError, nat, print } from "../src/index.js";
import {
  add_succ,
  add_zero,
  env,
  one_eq_one,
  outputs,
  three_mul_four,
  two_add_two,
  zero_eq_zero,
} from "./natural_numbers.js";

describe("natural_numbers example", () => {
  it("declares every proved result as a theorem in the prelude environment", () => {
    for (const thm of [zero_eq_zero, one_eq_one, two_add_two, three_mul_four, add_zero, add_succ]) {
      expect(env.get(thm)).toMatchObject({ kind: "theorem" });
    }
  });

  it("states closed arithmetic facts that hold definitionally", () => {
    expect(env.hasType(two_add_two, Eq(Nat, Nat.add(nat(2), nat(2)), nat(4)))).toBe(true);
    expect(env.hasType(three_mul_four, Eq(Nat, Nat.mul(nat(3), nat(4)), nat(12)))).toBe(true);
    expect(env.hasType(zero_eq_zero, Eq(Nat, nat(0), nat(0)))).toBe(true);
    expect(env.hasType(one_eq_one, Eq(Nat, nat(1), nat(1)))).toBe(true);
    // Wrong arithmetic is not inhabited by the same proofs.
    expect(env.hasType(two_add_two, Eq(Nat, Nat.add(nat(2), nat(2)), nat(5)))).toBe(false);
    expect(env.hasType(three_mul_four, Eq(Nat, Nat.mul(nat(3), nat(4)), nat(7)))).toBe(false);
  });

  it("instantiates the universally quantified theorems at concrete numerals", () => {
    expect(env.hasType(add_zero(nat(7)), Eq(Nat, Nat.add(nat(7), nat(0)), nat(7)))).toBe(true);
    expect(env.hasType(add_zero(nat(7)), Eq(Nat, Nat.add(nat(7), nat(0)), nat(8)))).toBe(false);
    expect(env.hasType(add_succ(nat(2), nat(3)), Eq(Nat, Nat.add(nat(2), Nat.succ(nat(3))), nat(6)))).toBe(true);
    expect(env.hasType(add_succ(nat(2), nat(3)), Eq(Nat, Nat.add(nat(2), nat(3)), nat(6)))).toBe(false);
  });

  it("rejects a false equation proved by Eq.refl in a cloned environment", () => {
    const copy = env.clone();
    expect(() => copy.theorem("two_add_two_is_five", Eq(Nat, Nat.add(nat(2), nat(2)), nat(5)), Eq.refl(Nat, nat(5)))).toThrow(
      TypeCheckError,
    );
    expect(copy.has("two_add_two_is_five")).toBe(false);
    expect(env.has("two_add_two_is_five")).toBe(false);
  });

  it("exports the exact printed outputs computed at load time", () => {
    expect(outputs).toEqual(["0 : Nat", "Nat.succ : Nat → Nat", "2 : Nat", "4", "12", "4"]);
    // The last output is the predecessor of 5, matching the normal form of nat(4).
    expect(outputs[5]).toBe(print(env.normalize(nat(4))));
  });
});

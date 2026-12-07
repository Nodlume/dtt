import { describe, expect, it } from "vitest";
import { Eq, Nat, TypeCheckError, lam, nat, print } from "../src/index.js";
import * as induction from "./induction.js";

describe("examples/induction", () => {
  it("registers every theorem with its stated type", () => {
    const { env } = induction;
    expect(print(env.typeOf(induction.nat_refl))).toBe("∀ n : Nat, Eq Nat n n");
    expect(print(env.typeOf(induction.zero_add))).toBe("∀ n : Nat, Eq Nat (Nat.add 0 n) n");
    expect(print(env.typeOf(induction.succ_add))).toBe(
      "∀ (n : Nat) (m : Nat), Eq Nat (Nat.add (Nat.succ n) m) (Nat.succ (Nat.add n m))",
    );
    expect(print(env.typeOf(induction.add_comm))).toBe("∀ (n : Nat) (m : Nat), Eq Nat (Nat.add n m) (Nat.add m n)");
    expect(print(env.typeOf(induction.le_two_four))).toBe("Le 2 4");
    for (const ref of [induction.nat_refl, induction.zero_add, induction.succ_add, induction.add_comm]) {
      expect(env.get(ref)).toMatchObject({ kind: "theorem" });
    }
  });

  it("defines is_zero as a def and Le as an inductive with refl and step", () => {
    const { env } = induction;
    expect(env.get(induction.is_zero)).toMatchObject({ kind: "def", name: "is_zero" });
    expect(env.get("Le")).toMatchObject({ kind: "inductive", name: "Le" });
    expect(env.has("Le.refl")).toBe(true);
    expect(env.has("Le.step")).toBe(true);
    expect(env.has("Le.rec")).toBe(true);
  });

  it("computes is_zero by large elimination", () => {
    const { env } = induction;
    expect(print(env.whnf(induction.is_zero(nat(0))))).toBe("True");
    expect(print(env.whnf(induction.is_zero(Nat.succ(nat(0)))))).toBe("False");
  });

  it("lets the theorems be applied as lemmas to concrete arguments", () => {
    const env = induction.env.clone();
    const { Le, le_trans, le_two_four, zero_add } = induction;
    const composed = env.theorem(
      "le_two_four_again",
      Le(nat(2), nat(4)),
      le_trans(nat(2), nat(2), nat(4), Le.refl(nat(2)), le_two_four),
    );
    expect(print(env.typeOf(composed))).toBe("Le 2 4");
    const instance = env.theorem("zero_add_three", Eq(Nat, Nat.add(nat(0), nat(3)), nat(3)), zero_add(nat(3)));
    expect(env.get(instance)).toMatchObject({ kind: "theorem" });
  });

  it("rejects a proof of a different statement than the one claimed", () => {
    const env = induction.env.clone();
    // refl proves n = n, not 0 + n = n for an arbitrary n.
    expect(() =>
      env.theorem(
        "bogus_zero_add",
        [["n", Nat]],
        (n) => Eq(Nat, Nat.add(nat(0), n), n),
        (n) => Eq.refl(Nat, n),
      ),
    ).toThrow(TypeCheckError);
    expect(() => env.theorem("bogus_le", induction.Le(nat(4), nat(2)), induction.Le.refl(nat(4)))).toThrow(
      TypeCheckError,
    );
    expect(() => env.theorem("bogus_lam", Eq(Nat, nat(0), nat(1)), lam("x", Nat, (x) => x))).toThrow(TypeCheckError);
  });

  it("does not leak declarations added to a clone back into the module env", () => {
    const clone = induction.env.clone();
    clone.axiom("extra_axiom", Nat);
    expect(clone.has("extra_axiom")).toBe(true);
    expect(induction.env.has("extra_axiom")).toBe(false);
  });

  it("exposes recursor signatures in checks", () => {
    expect(induction.checks).toHaveLength(2);
    expect(induction.checks[0]).toMatch(/^Nat\.rec.* : /);
    expect(induction.checks[1]).toMatch(/^Le\.rec.* : /);
  });
});

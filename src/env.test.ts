import { describe, expect, it } from "vitest";
import * as firstOrder from "../examples/first_order.js";
import * as induction from "../examples/induction.js";
import * as logic from "../examples/logic.js";
import * as naturalNumbers from "../examples/natural_numbers.js";
import {
  Environment,
  Eq,
  Nat,
  Or,
  Prop,
  Type,
  TypeCheckError,
  and,
  arrow,
  constant,
  lam,
  nat,
  or,
  pi,
  print,
  registerPrelude,
} from "./index.js";

describe("Environment", () => {
  it("starts empty, or with the prelude", () => {
    expect(new Environment().names()).toEqual([]);
    const env = Environment.withPrelude();
    for (const name of [
      "True",
      "False",
      "Not",
      "And",
      "Or",
      "Iff",
      "Exists",
      "Eq",
      "Nat",
      "Bool",
      "Prod",
      "Sigma",
      "Nat.add",
      "Eq.subst",
      "Nat.rec",
    ]) {
      expect(env.has(name), name).toBe(true);
    }
  });

  it("builds and kernel-checks the prelude on an empty trusted base with zero axioms", () => {
    const env = new Environment();
    registerPrelude(env);
    expect(env.names()).toEqual(Environment.withPrelude().names());
    expect(env.names().filter((name) => env.get(name)?.kind === "axiom")).toEqual([]);
  });

  it("hands out independent copies of the prelude", () => {
    const a = Environment.withPrelude();
    const b = Environment.withPrelude();
    const extra = a.axiom("extra", Nat);
    expect(a.has(extra)).toBe(true);
    expect(b.has(extra)).toBe(false);
    expect(a.clone().has(extra)).toBe(true);
  });

  it("accepts both high-level handle declarations and low-level AST declarations", () => {
    const env = Environment.withPrelude();
    env
      .addAxiom("p", Prop)
      .addDefinition("double", arrow(Nat, Nat), lam("n", Nat, (n) => Nat.add(n, n)))
      .addTheorem("p_imp_p", arrow(constant("p"), constant("p")), lam("h", constant("p"), (h) => h))
      .addInductive({
        name: "Unit",
        numParams: 0,
        type: Type,
        ctors: [{ name: "Unit.unit", type: constant("Unit") }],
      });
    const triple = env.def("triple", [["n", Nat]], Nat, (n) => Nat.add(n, Nat.add(n, n)));
    expect(print(env.normalize(triple(nat(3))))).toBe("9");
    expect(print(env.typeOf("p_imp_p"))).toBe("p → p");
    expect(print(env.typeOf("Unit.rec", 1))).toBe("∀ motive : Unit → Type, motive Unit.unit → ∀ t : Unit, motive t");
    expect(env.get("double")).toMatchObject({ kind: "def" });
    expect(env.get(triple)).toMatchObject({ kind: "def" });
    expect(env.has(Or)).toBe(true);
  });

  it("checks a term against a type", () => {
    const env = Environment.withPrelude();
    const identity = lam("α", Type, (alpha) => lam("x", alpha, (x) => x));
    const expected = pi("α", Type, (alpha) => arrow(alpha, alpha));
    expect(env.hasType(identity, expected)).toBe(true);
    expect(env.hasType(identity, arrow(Type, Type))).toBe(false);
    expect(() => env.check(identity, arrow(Type, Type))).toThrow(/type mismatch/);
  });

  it("labels a type error with its declaration and leaves the environment unchanged", () => {
    const env = Environment.withPrelude();
    const a = env.axiom("a", Nat);
    const before = env.names().slice();
    try {
      env.theorem("wrong", Eq(Nat, a, nat(0)), Eq.refl(Nat, a));
      throw new Error("expected a TypeCheckError");
    } catch (error) {
      if (!(error instanceof TypeCheckError)) throw error;
      expect(error.declaration).toBe("wrong");
      expect(error.message).toBe(
        "wrong: type mismatch\n  the term     Eq.refl Nat a\n  has type     Eq Nat a a\n  but expected Eq Nat a 0",
      );
    }
    expect(env.names()).toEqual(before);
  });
});

describe("examples", () => {
  const baseCount = Environment.withPrelude().names().length;

  const userDecls = (env: Environment): string[] =>
    env
      .names()
      .slice(baseCount)
      .flatMap((name) => {
        const d = env.get(name)!;
        return d.kind === "axiom" || d.kind === "def" || d.kind === "theorem" || d.kind === "inductive"
          ? [`${d.kind} ${d.name}`]
          : [];
      });

  it("verifies all four TypeScript example modules through the kernel", () => {
    expect(userDecls(firstOrder.env)).toEqual([
      "axiom Person",
      "axiom Human",
      "axiom Mortal",
      "axiom socrates",
      "axiom father",
      "axiom Parent",
      "axiom all_mortal",
      "axiom socrates_human",
      "theorem socrates_mortal",
      "theorem someone_mortal",
      "axiom father_is_parent",
      "theorem everyone_has_parent",
      "theorem mortal_of_human",
      "theorem not_and_of_not_or_not",
    ]);

    expect(userDecls(logic.env)).toEqual([
      "axiom P",
      "axiom Q",
      "axiom R",
      "theorem modus_ponens",
      "theorem syllogism",
      "theorem and_intro",
      "theorem and_left",
      "theorem or_inl",
      "theorem true_trivial",
      "theorem ex_falso",
      "theorem and_comm",
      "theorem or_comm",
      "theorem contrapositive",
      "theorem not_not_intro",
      "theorem and_comm_iff",
    ]);

    expect(userDecls(naturalNumbers.env)).toEqual([
      "theorem zero_eq_zero",
      "theorem one_eq_one",
      "theorem two_add_two",
      "theorem three_mul_four",
      "theorem add_zero",
      "theorem add_succ",
    ]);

    expect(userDecls(induction.env)).toEqual([
      "theorem nat_refl",
      "theorem zero_add",
      "theorem succ_add",
      "theorem add_comm",
      "def is_zero",
      "theorem zero_ne_succ",
      "inductive Le",
      "theorem le_two_four",
      "theorem le_trans",
    ]);
  });

  it("computes the exact outputs in natural_numbers.ts", () => {
    expect(naturalNumbers.outputs).toEqual(["0 : Nat", "Nat.succ : Nat → Nat", "2 : Nat", "4", "12", "4"]);
  });

  it("proves the first-order and induction theorems with their expected statements", () => {
    expect(print(firstOrder.env.typeOf(firstOrder.socrates_mortal))).toBe("Mortal socrates");
    expect(print(firstOrder.env.typeOf(firstOrder.everyone_has_parent))).toBe("∀ x : Person, ∃ y : Person, Parent y x");
    expect(firstOrder.env.get(firstOrder.socrates_mortal)).toMatchObject({ kind: "theorem" });

    expect(print(induction.env.typeOf(induction.add_comm))).toBe("∀ (n : Nat) (m : Nat), Eq Nat (Nat.add n m) (Nat.add m n)");
    expect(print(induction.env.typeOf(induction.le_trans))).toBe(
      "∀ (a : Nat) (b : Nat) (c : Nat), Le a b → Le b c → Le a c",
    );
  });

  it("rejects each example theorem once its proof is replaced by another theorem's", () => {
    const env = logic.env.clone();
    expect(() => env.theorem("swapped", arrow(and(logic.P, logic.Q), logic.P), logic.and_comm)).toThrow(TypeCheckError);
    expect(() => env.theorem("swapped", arrow(logic.P, or(logic.P, logic.Q)), logic.and_left)).toThrow(TypeCheckError);
  });
});

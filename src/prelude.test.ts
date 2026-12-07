import { describe, expect, it } from "vitest";
import { Environment } from "./env.js";
import { And, Bool, Eq, Exists, False, Iff, Nat, Or, Prod, Sigma, True, prelude, registerPrelude, rfl } from "./prelude.js";
import { Prop, Type, nat } from "./term.js";

describe("prelude handles", () => {
  it("expose names, arities and bundled members matching their declarations", () => {
    expect(True.name).toBe("True");
    expect(True.intro.name).toBe("True.intro");
    expect(And.arity).toBe(2);
    expect(And.intro.arity).toBe(4);
    expect(Eq.arity).toBe(3);
    expect(Eq.rec.arity).toBe(6);
    expect(Nat.succ.arity).toBe(1);
    expect(Bool.true.name).toBe("Bool.true");
    expect(prelude.Eq).toBe(Eq);
    expect(prelude.Nat).toBe(Nat);
  });

  it("are frozen so callers cannot rewire them", () => {
    expect(Object.isFrozen(And)).toBe(true);
    expect(Object.isFrozen(prelude)).toBe(true);
  });

  it("enforce arity when applied", () => {
    const wrongArity = And as unknown as (...args: unknown[]) => unknown;
    expect(() => wrongArity(Prop)).toThrow(TypeError);
  });

  it("select a universe level on large recursors but not on small ones", () => {
    expect(Nat.rec(1).arity).toBe(4);
    expect(() => Nat.rec(-1)).toThrow(TypeError);
    expect(Or.rec.largeElim).toBe(false);
    expect(Exists.rec.largeElim).toBe(false);
  });
});

describe("registerPrelude", () => {
  const env = new Environment();
  registerPrelude(env);

  it("declares every standard inductive, constructor, theorem and definition", () => {
    const expected = [
      "True", "True.intro", "False", "Not", "And", "And.intro", "And.left", "And.right",
      "Or", "Or.inl", "Or.inr", "Or.elim", "Iff", "Iff.intro", "Iff.mp", "Iff.mpr",
      "trivial", "False.elim", "absurd", "Exists", "Exists.intro", "Exists.elim",
      "Eq", "Eq.refl", "Eq.subst", "Eq.symm", "Eq.trans", "rfl", "congrArg",
      "Nat", "Nat.zero", "Nat.succ", "Nat.add", "Nat.mul", "Nat.pred",
      "Bool", "Bool.false", "Bool.true", "Bool.not",
      "Prod", "Prod.mk", "Prod.fst", "Prod.snd", "Sigma", "Sigma.mk", "Sigma.fst", "Sigma.snd",
    ];
    for (const name of expected) {
      expect(env.has(name), name).toBe(true);
    }
  });

  it("registers no axioms", () => {
    for (const name of env.names()) {
      expect(env.get(name)).not.toMatchObject({ kind: "axiom" });
    }
  });

  it("classifies declarations by kind", () => {
    expect(env.get("Nat")).toMatchObject({ kind: "inductive", ctors: ["Nat.zero", "Nat.succ"] });
    expect(env.get("Bool")).toMatchObject({ kind: "inductive", ctors: ["Bool.false", "Bool.true"] });
    expect(env.get("And.left")).toMatchObject({ kind: "theorem" });
    expect(env.get("Nat.add")).toMatchObject({ kind: "def" });
    expect(env.get("Eq")).toMatchObject({ kind: "inductive", numParams: 2, numIndices: 1 });
  });

  it("type-checks handle-built terms against the installed declarations", () => {
    expect(env.hasType(True, Prop)).toBe(true);
    expect(env.hasType(Nat, Type)).toBe(true);
    expect(env.hasType(Prod(Nat, Bool), Type)).toBe(true);
    expect(env.hasType(Iff(True, False), Prop)).toBe(true);
    expect(env.hasType(Sigma, Type)).toBe(false);
    expect(env.hasType(rfl(Nat, nat(2)), Eq(Nat, nat(2), nat(2)))).toBe(true);
    expect(env.hasType(And.intro(True, True, True.intro, True.intro), And(True, True))).toBe(true);
  });

  it("computes with the definitions", () => {
    expect(env.isDefEq(Nat.add(nat(2), nat(3)), nat(5))).toBe(true);
    expect(env.isDefEq(Nat.mul(nat(2), nat(3)), nat(6))).toBe(true);
    expect(env.isDefEq(Nat.pred(nat(0)), nat(0))).toBe(true);
    expect(env.isDefEq(Nat.pred(nat(4)), nat(3))).toBe(true);
    expect(env.isDefEq(Bool.not(Bool.true), Bool.false)).toBe(true);
    expect(env.isDefEq(Nat.add(nat(2), nat(3)), nat(6))).toBe(false);
    expect(env.isDefEq(Prod.fst(Nat, Bool, Prod.mk(Nat, Bool, nat(1), Bool.true)), nat(1))).toBe(true);
  });

  it("rejects ill-typed terms", () => {
    expect(env.hasType(And.intro(True, True, True.intro, nat(0)), And(True, True))).toBe(false);
    expect(env.hasType(Eq.refl(Nat, nat(1)), Eq(Nat, nat(1), nat(2)))).toBe(false);
  });

  it("fails when registered twice into the same environment", () => {
    const twice = new Environment();
    registerPrelude(twice);
    expect(() => registerPrelude(twice)).toThrow();
  });

  it("is what Environment.withPrelude installs, independently per clone", () => {
    const a = Environment.withPrelude();
    const b = Environment.withPrelude();
    expect(a.names().sort()).toEqual(env.names().sort());
    a.addAxiom("P", Prop);
    expect(a.has("P")).toBe(true);
    expect(b.has("P")).toBe(false);
  });
});

import { describe, expect, it } from "vitest";
import { And, Or, TypeCheckError, and, arrow, iff, lam, not, or, print, True } from "../src/index.js";
import {
  P,
  Q,
  R,
  and_comm,
  and_comm_iff,
  and_intro,
  and_left,
  checks,
  contrapositive,
  env,
  ex_falso,
  modus_ponens,
  not_not_intro,
  or_comm,
  or_inl,
  syllogism,
  true_trivial,
} from "./logic.js";

describe("logic example", () => {
  it("declares P, Q and R as axioms and every proved result as a theorem", () => {
    for (const axiom of [P, Q, R]) {
      expect(env.get(axiom)).toMatchObject({ kind: "axiom" });
    }
    const theorems = [
      modus_ponens,
      syllogism,
      and_intro,
      and_left,
      or_inl,
      true_trivial,
      ex_falso,
      and_comm,
      or_comm,
      contrapositive,
      not_not_intro,
      and_comm_iff,
    ];
    for (const thm of theorems) {
      expect(env.get(thm)).toMatchObject({ kind: "theorem" });
    }
  });

  it("states each theorem with the expected proposition", () => {
    // Hypotheses become leading binders of the stated type.
    expect(env.isDefEq(env.typeOf(modus_ponens), arrow(P, arrow(arrow(P, Q), Q)))).toBe(true);
    expect(env.isDefEq(env.typeOf(and_left), arrow(and(P, Q), P))).toBe(true);
    expect(env.isDefEq(env.typeOf(or_comm), arrow(or(P, Q), or(Q, P)))).toBe(true);
    expect(env.isDefEq(env.typeOf(not_not_intro), arrow(P, not(not(P))))).toBe(true);
    // Hypothesis-free theorems state their proposition directly.
    expect(env.isDefEq(env.typeOf(true_trivial), True)).toBe(true);
    expect(env.isDefEq(env.typeOf(and_comm_iff), iff(and(P, Q), and(Q, P)))).toBe(true);
  });

  it("produces proof terms that inhabit their statements and nothing else", () => {
    expect(env.hasType(and_comm, arrow(and(P, Q), and(Q, P)))).toBe(true);
    expect(env.hasType(and_comm, arrow(and(P, Q), and(P, Q)))).toBe(false);
    expect(env.hasType(or_comm, arrow(or(P, Q), or(P, Q)))).toBe(false);
  });

  it("applies theorems to hypotheses to derive their conclusions", () => {
    const hp = env.axiom("hp_local", P);
    const hq = env.axiom("hq_local", Q);
    const pair = and_intro(hp, hq);
    expect(env.hasType(pair, and(P, Q))).toBe(true);
    expect(env.hasType(and_left(pair), P)).toBe(true);
    expect(env.hasType(and_comm(pair), and(Q, P))).toBe(true);
    expect(env.hasType(or_comm(or_inl(hp)), or(Q, P))).toBe(true);
    expect(env.hasType(or_inl(hp), or(P, Q))).toBe(true);
  });

  it("rejects ill-typed proofs when checked in a cloned environment", () => {
    const copy = env.clone();
    expect(() => copy.theorem("bad_swap", arrow(and(P, Q), and(P, Q)), and_comm)).toThrow(TypeCheckError);
    expect(() => copy.theorem("bad_ex_falso", P, ex_falso)).toThrow(TypeCheckError);
    expect(() => copy.axiom("P", Q)).toThrow(/already declared/);
    // The shared environment is untouched by the clone.
    expect(env.has("bad_swap")).toBe(false);
  });

  it("builds Or/And terms that do not check against swapped propositions", () => {
    const hp = env.axiom("hp_other", P);
    expect(env.hasType(Or.inl(P, Q, hp), or(P, Q))).toBe(true);
    expect(env.hasType(Or.inl(P, Q, hp), or(Q, P))).toBe(false);
    expect(env.hasType(lam("h", and(P, Q), (h) => And.left(P, Q, h)), arrow(and(P, Q), P))).toBe(true);
  });

  it("reports term : type strings for modus_ponens and and_comm_iff", () => {
    expect(checks).toHaveLength(2);
    expect(checks[0]).toBe(`${print(modus_ponens)} : ${print(env.typeOf(modus_ponens))}`);
    expect(checks[1]).toBe(`${print(and_comm_iff)} : ${print(env.typeOf(and_comm_iff))}`);
    expect(checks[1]).toMatch(/ : .*↔/);
  });
});

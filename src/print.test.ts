import { describe, expect, it } from "vitest";
import {
  Nat,
  Prop,
  Type,
  and,
  app,
  arrow,
  constSym,
  constant,
  exists,
  fnSym,
  forall,
  fun,
  fvar,
  iff,
  lam,
  letIn,
  nat,
  not,
  or,
  pi,
  print,
  sort,
} from "./index.js";

const A = constSym("A");
const B = constSym("B");
const P = fnSym("P", 1);
const Q = constSym("Q");
const R = constSym("R");
const f = fnSym("f", 2);
const u = fnSym("u", 1);
const a = constSym("a");
const b = constSym("b");

describe("print", () => {
  it("prints universes, application and arrows", () => {
    expect(print(sort(0))).toBe("Prop");
    expect(print(sort(1))).toBe("Type");
    expect(print(sort(3))).toBe("Type 2");
    expect(print(app(f, app(a, b), sort(2)))).toBe("f (a b) (Type 1)");
    expect(print(arrow(A, arrow(B, A)))).toBe("A → B → A");
    expect(print(arrow(arrow(A, B), A))).toBe("(A → B) → A");
  });

  it("prints a dependent function type with ∀ and an unused one as an arrow", () => {
    expect(print(pi("x", A, (x) => P(x)))).toBe("∀ x : A, P x");
    expect(print(pi("x", A, () => B))).toBe("A → B");
    expect(print(forall([["x", A], ["y", B]], (x, y) => f(x, y)))).toBe("∀ (x : A) (y : B), f x y");
  });

  it("prints lambdas, grouping consecutive binders", () => {
    expect(print(lam("x", A, (x) => lam("y", B, (y) => f(x, y))))).toBe("fun (x : A) (y : B) => f x y");
    expect(print(lam("x", A, () => B))).toBe("fun _ : A => B");
  });

  it("prints let expressions", () => {
    expect(print(letIn("x", A, a, (x) => u(x)))).toBe("let x : A := a; u x");
    expect(print(app(u, letIn("x", A, a, (x) => x)))).toBe("u (let x : A := a; x)");
  });

  it("parenthesises a binder unless nothing follows it", () => {
    expect(print(app(lam("x", A, (x) => x), a))).toBe("(fun x : A => x) a");
    expect(print(u(lam("x", A, (x) => x)))).toBe("u (fun x : A => x)");
    expect(print(arrow(pi("x", A, (x) => P(x)), Q))).toBe("(∀ x : A, P x) → Q");
    expect(print(arrow(Q, pi("x", A, (x) => P(x))))).toBe("Q → ∀ x : A, P x");
    expect(print(and(pi("x", A, (x) => P(x)), Q))).toBe("(∀ x : A, P x) ∧ Q");
    expect(print(lam("h", pi("x", A, (x) => P(x)), (h) => h))).toBe("fun h : (∀ x : A, P x) => h");
  });

  it("prints the logical notation and numerals with minimal parentheses", () => {
    expect(print(and(Q, or(R, Q)))).toBe("Q ∧ (R ∨ Q)");
    expect(print(or(and(Q, R), Q))).toBe("Q ∧ R ∨ Q");
    expect(print(and(and(Q, R), Q))).toBe("(Q ∧ R) ∧ Q");
    expect(print(not(and(Q, R)))).toBe("¬(Q ∧ R)");
    expect(print(not(not(Q)))).toBe("¬¬Q");
    expect(print(u(not(Q)))).toBe("u (¬Q)");
    expect(print(iff(arrow(Q, R), not(Q)))).toBe("Q → R ↔ ¬Q");
    expect(print(arrow(Q, iff(R, Q)))).toBe("Q → (R ↔ Q)");
    expect(print(iff(iff(Q, R), Q))).toBe("(Q ↔ R) ↔ Q");
    expect(print(exists("x", A, (x) => P(x)))).toBe("∃ x : A, P x");
    expect(print(Nat.succ(Nat.succ(Nat.zero)))).toBe("2");
    expect(print(Nat.succ(a))).toBe("Nat.succ a");
  });

  it("can print the exact term without notation and in plain ASCII", () => {
    expect(print(and(Q, not(R)), { notation: false })).toBe("And Q (Not R)");
    expect(print(nat(2), { notation: false })).toBe("Nat.succ (Nat.succ Nat.zero)");
    expect(print(Nat.zero, { notation: false })).toBe("Nat.zero");
    const complex = forall([["x", A]], (x) =>
      arrow(
        P(x),
        exists("y", B, (y) => iff(and(f(x, y), not(Q)), R)),
      ),
    );
    expect(print(complex, { ascii: true })).toBe("forall x : A, P x -> exists y : B, f x y /\\ Not Q <-> R");
  });

  it("renames a binder that would capture a constant, a free variable or an outer binder", () => {
    expect(print(lam("u", A, (x) => u(x)))).toBe("fun u_1 : A => u u_1");
    expect(print(lam("h", A, (x) => app(fvar("h"), x)))).toBe("fun h_1 : A => h h_1");
    expect(print(lam("x", A, (x) => lam("x", A, (y) => f(x, y))))).toBe("fun (x : A) (x_1 : A) => f x x_1");
    expect(print(lam("x", A, () => lam("x", A, (y) => u(y))))).toBe("fun (_ : A) (x : A) => u x");
  });

  it("names an anonymous binder that turns out to be used", () => {
    expect(print(pi("_", A, (x) => P(x)))).toBe("∀ a : A, P a");
  });

  it("keeps a numeral argument from being read as a universe level", () => {
    expect(print(f(Type, nat(1)))).toBe("f Type (1)");
  });

  it("prints unapplied symbol and recursor handles directly", () => {
    expect(print(Nat)).toBe("Nat");
    expect(print(Nat.zero)).toBe("0");
    expect(print(Nat.succ)).toBe("Nat.succ");
    expect(print(Nat.rec(0))).toBe("Nat.rec.{0}");
    expect(print(Nat.rec(1))).toBe("Nat.rec.{1}");
    expect(print(constant("Custom.rec", 0, 1))).toBe("Custom.rec.{0, 1}");
  });
});

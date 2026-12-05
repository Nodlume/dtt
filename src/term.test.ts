import { describe, expect, it } from "vitest";
import {
  Nat as PreludeNat,
  Prop,
  Type,
  abstract,
  app,
  arrow,
  constant,
  constants,
  equals,
  freeVars,
  fvar,
  hasLooseBVar,
  instantiate,
  isClosed,
  lam,
  lamOver,
  letIn,
  nat,
  pi,
  piOver,
  sort,
  spine,
  toTerm,
  typeN,
} from "./index.js";
import type { Term } from "./index.js";

const bvar = (index: number): Term => ({ kind: "bvar", index });
const Nat = constant("Nat");

describe("constructors", () => {
  it("names the universes", () => {
    expect(Prop).toEqual({ kind: "sort", level: 0 });
    expect(Type).toEqual({ kind: "sort", level: 1 });
    expect(typeN(1)).toEqual(sort(2));
    expect(() => sort(-1)).toThrow(/invalid universe level/);
    expect(() => typeN(-1)).toThrow(/invalid universe level/);
  });

  it("nests application to the left", () => {
    const [f, a, b] = [constant("f"), constant("a"), constant("b")];
    expect(app(f, a, b)).toEqual({ kind: "app", fn: { kind: "app", fn: f, arg: a }, arg: b });
    expect(app(f)).toBe(f);
  });

  it("binds the callback's variable as de Bruijn index 0", () => {
    expect(lam("x", Nat, (x) => x)).toEqual({ kind: "lam", name: "x", type: Nat, body: bvar(0) });
    expect(pi("x", Nat, (x) => app(constant("P"), x))).toEqual({
      kind: "pi",
      name: "x",
      type: Nat,
      body: app(constant("P"), bvar(0)),
    });
  });

  it("counts outward through nested binders", () => {
    const k = lam("x", Nat, (x) => lam("y", Nat, () => x));
    expect(k.body).toEqual({ kind: "lam", name: "y", type: Nat, body: bvar(1) });
  });

  it("lets a later binder type mention an earlier variable", () => {
    const t = pi("A", Type, (A) => pi("x", A, () => A));
    expect(t.body).toEqual({ kind: "pi", name: "x", type: bvar(0), body: bvar(1) });
  });

  it("builds right-nested arrows that do not capture", () => {
    const t = pi("A", Type, (A) => arrow(A, A, A));
    expect(t.body).toEqual({
      kind: "pi",
      name: "_",
      type: bvar(0),
      body: { kind: "pi", name: "_", type: bvar(1), body: bvar(2) },
    });
  });

  it("builds let and numerals", () => {
    expect(letIn("x", Nat, nat(1), (x) => x)).toEqual({
      kind: "let",
      name: "x",
      type: Nat,
      value: nat(1),
      body: bvar(0),
    });
    expect(nat(2)).toEqual(app(constant("Nat.succ"), app(constant("Nat.succ"), constant("Nat.zero"))));
    expect(() => nat(-1)).toThrow(/not a natural number/);
  });

  it("produces pure JSON-serialisable AST nodes even when given rich prelude handles", () => {
    const t = lam("x", PreludeNat, (x) => app(PreludeNat.rec(1), PreludeNat.succ, x));
    expect(JSON.parse(JSON.stringify(t))).toEqual(t);
    expect(toTerm(PreludeNat)).toEqual(constant("Nat"));
    expect(toTerm(PreludeNat.succ)).toEqual(constant("Nat.succ"));
  });
});

describe("instantiate and abstract", () => {
  it("opens a binder", () => {
    const body = lam("x", Nat, (x) => app(constant("f"), x, x)).body;
    expect(instantiate(body, nat(0))).toEqual(app(constant("f"), nat(0), nat(0)));
  });

  it("reaches under inner binders", () => {
    const outer = lam("x", Nat, (x) => lam("y", Nat, (y) => app(x, y)));
    expect(instantiate(outer.body, constant("c"))).toEqual(lam("y", Nat, (y) => app(constant("c"), y)));
  });

  it("is undone by abstract", () => {
    const body = lam("x", Nat, (x) => lam("y", x, (y) => app(x, y))).body;
    expect(abstract(instantiate(body, fvar("h")), "h")).toEqual(body);
  });

  it("returns the same node when nothing changes", () => {
    const t = app(constant("f"), constant("a"));
    expect(instantiate(t, Nat)).toBe(t);
    expect(abstract(t, "x")).toBe(t);
  });

  it("builds telescopes from locals", () => {
    const locals = [
      { name: "A", type: Type },
      { name: "x", type: fvar("A") },
    ];
    expect(piOver(locals, fvar("A"))).toEqual(pi("A", Type, (A) => pi("x", A, () => A)));
    expect(lamOver(locals, fvar("x"))).toEqual(lam("A", Type, (A) => lam("x", A, (x) => x)));
  });
});

describe("inspection", () => {
  it("compares up to binder names and unwraps symbol handles", () => {
    expect(equals(lam("x", Nat, (x) => x), lam("y", Nat, (y) => y))).toBe(true);
    expect(equals(lam("x", Nat, (x) => x), lam("x", Prop, (x) => x))).toBe(false);
    expect(equals(lam("x", Nat, (x) => x), pi("x", Nat, (x) => x))).toBe(false);
    expect(equals(constant("Nat.rec", 0), constant("Nat.rec", 1))).toBe(false);
    expect(equals(fvar("a"), constant("a"))).toBe(false);
    expect(equals(PreludeNat, constant("Nat"))).toBe(true);
    expect(equals(PreludeNat.succ, constant("Nat.succ"))).toBe(true);
  });

  it("splits an application into head and arguments", () => {
    const [f, a, b] = [constant("f"), constant("a"), constant("b")];
    expect(spine(app(f, a, b))).toEqual([f, [a, b]]);
    expect(spine(f)).toEqual([f, []]);
  });

  it("detects loose bound variables", () => {
    const body = lam("x", Nat, (x) => lam("y", Nat, () => x)).body;
    expect(hasLooseBVar(body)).toBe(true);
    expect(hasLooseBVar(lam("x", Nat, () => Nat).body)).toBe(false);
    expect(isClosed(body)).toBe(false);
    expect(isClosed(lam("x", Nat, (x) => x))).toBe(true);
  });

  it("collects free variables and constants", () => {
    const t = lam("x", constant("A"), (x) => app(constant("f"), fvar("h"), x, fvar("k"), fvar("h")));
    expect([...freeVars(t)]).toEqual(["h", "k"]);
    expect([...constants(t)]).toEqual(["A", "f"]);
  });
});

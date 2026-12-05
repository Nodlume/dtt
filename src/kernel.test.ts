import { describe, expect, it } from "vitest";
import {
  And,
  Bool,
  Environment,
  Eq,
  Exists,
  False,
  Nat,
  Not,
  Or,
  Prop,
  True,
  Type,
  TypeCheckError,
  and,
  app,
  arrow,
  congrArg,
  constant,
  equals,
  exists,
  forall,
  fun,
  fvar,
  lam,
  letIn,
  nat,
  neq,
  or,
  pi,
  print,
  sort,
  typeN,
} from "./index.js";
import type { Context, TermInput } from "./index.js";

const prelude = (): Environment => Environment.withPrelude();
const typeOf = (term: TermInput): string => print(prelude().infer(term));

function rejection(action: () => unknown): string {
  try {
    action();
  } catch (error) {
    if (error instanceof TypeCheckError) return error.message;
    throw error;
  }
  throw new Error("expected a TypeCheckError");
}

describe("typing rules", () => {
  it("puts each universe in the next one", () => {
    const env = new Environment();
    expect(env.infer(Prop)).toEqual(Type);
    expect(env.infer(Type)).toEqual(sort(2));
    expect(env.hasType(Type, Type)).toBe(false);
  });

  it("types constants, application and lambda", () => {
    expect(typeOf(Nat.succ)).toBe("Nat → Nat");
    expect(typeOf(Nat.succ(nat(0)))).toBe("Nat");
    expect(typeOf(lam("n", Nat, (n) => Nat.succ(n)))).toBe("Nat → Nat");
    expect(typeOf(fun([["α", Type], ["x", (α) => α]], (_α, x) => x))).toBe("∀ α : Type, α → α");
  });

  it("substitutes the argument into a dependent result type", () => {
    expect(typeOf(Eq.refl(Nat, nat(2)))).toBe("Eq Nat 2 2");
    expect(typeOf(lam("n", Nat, (n) => Eq.refl(Nat, n)))).toBe("∀ n : Nat, Eq Nat n n");
  });

  it("computes the universe of a function type, with Prop impredicative", () => {
    expect(typeOf(arrow(Nat, Nat))).toBe("Type");
    expect(typeOf(arrow(Nat, Prop))).toBe("Type");
    expect(typeOf(arrow(Type, Nat))).toBe("Type 1");
    expect(typeOf(pi("p", Prop, (p) => p))).toBe("Prop");
    expect(typeOf(forall([["α", Type], ["x", (α) => α]], (α, x) => Eq(α, x, x)))).toBe("Prop");
    expect(typeOf(pi("α", typeN(1), () => True))).toBe("Prop");
  });

  it("types let by substituting the value", () => {
    expect(typeOf(letIn("n", Nat, nat(2), (n) => Eq.refl(Nat, n)))).toBe("Eq Nat 2 2");
  });

  it("types terms with free variables against a context", () => {
    const env = prelude();
    const α = fvar("α");
    const x = fvar("x");
    const ctx: Context = [
      { name: "α", type: Type },
      { name: "x", type: α },
    ];
    expect(print(env.infer(Eq.refl(α, x), ctx))).toBe("Eq α x x");
    expect(rejection(() => env.infer(Eq.refl(α, x)))).toMatch(/unknown free variable "α"/);
    expect(rejection(() => env.infer(x, [{ name: "x", type: constant("Nope") }]))).toMatch(/unknown constant "Nope"/);
  });

  it.each<[string, TermInput, RegExp]>([
    ["Nat.succ Nat", Nat.succ(Nat), /type mismatch[^]*the argument Nat[^]*has type +Type[^]*but expected Nat/],
    ["Nat.zero Nat.zero", app(Nat.zero, Nat.zero), /function expected: 0 has type Nat/],
    ["fun x : Nat.zero => x", lam("x", Nat.zero, (x) => x), /type expected: 0 has type Nat/],
    ["Nat → Nat.zero", arrow(Nat, Nat.zero), /type expected/],
    ["missing", constant("missing"), /unknown constant "missing"/],
    ["Nat.succ.{1}", constant("Nat.succ", 1), /does not take universe levels/],
    ["let n : Nat := Nat; n", letIn("n", Nat, Nat, (n) => n), /type mismatch/],
    ["Eq.refl Nat Bool.true", Eq.refl(Nat, Bool.true), /type mismatch/],
  ])("rejects %s", (_label, term, pattern) => {
    expect(rejection(() => prelude().infer(term))).toMatch(pattern);
  });

  it("rejects a term with a loose bound variable", () => {
    expect(rejection(() => prelude().infer({ kind: "bvar", index: 0 }))).toMatch(/loose bound variable/);
  });

  it("rejects hand-built terms with an impossible universe level", () => {
    expect(rejection(() => prelude().infer({ kind: "sort", level: -1 }))).toMatch(/invalid universe level -1/);
    expect(rejection(() => prelude().infer({ kind: "sort", level: 0.5 }))).toMatch(/invalid universe level 0.5/);
    expect(rejection(() => prelude().infer({ kind: "const", name: "Nat.rec", levels: [-1] }))).toMatch(/invalid universe level/);
  });

  it("accepts true statements that need large elimination or a careful motive", () => {
    const env = prelude();
    const is_true = env.def("is_true", [["b", Bool]], Prop, (b) =>
      Bool.rec(1)(lam("_", Bool, () => Prop), False, True, b),
    );
    env.theorem(
      "true_ne_false",
      neq(Bool, Bool.true, Bool.false),
      lam("h", Eq(Bool, Bool.true, Bool.false), (h) =>
        Eq.subst(Bool, is_true, Bool.true, Bool.false, h, True.intro),
      ),
    );
    env.theorem(
      "succ_injective",
      [
        ["n", Nat],
        ["m", Nat],
        ["h", (n, m) => Eq(Nat, Nat.succ(n), Nat.succ(m))],
      ],
      (n, m) => Eq(Nat, n, m),
      (n, m, h) => congrArg(Nat, Nat, Nat.succ(n), Nat.succ(m), Nat.pred, h),
    );
    expect(env.get("true_ne_false")).toMatchObject({ kind: "theorem" });
    expect(env.get("succ_injective")).toMatchObject({ kind: "theorem" });
  });
});

describe("definitional equality", () => {
  it("applies beta, let and definition unfolding", () => {
    const env = prelude();
    expect(env.isDefEq(app(lam("n", Nat, (n) => Nat.succ(n)), nat(1)), nat(2))).toBe(true);
    expect(env.isDefEq(letIn("n", Nat, nat(1), (n) => Nat.succ(n)), nat(2))).toBe(true);
    expect(env.isDefEq(Not(True), arrow(True, False))).toBe(true);
    const two = env.def("two", Nat, Nat.succ(nat(1)));
    expect(env.isDefEq(two, nat(2))).toBe(true);
  });

  it("computes with recursors", () => {
    const env = prelude();
    expect(env.isDefEq(Nat.add(nat(2), nat(3)), nat(5))).toBe(true);
    expect(env.isDefEq(Nat.add(nat(2), nat(3)), nat(6))).toBe(false);
    expect(env.isDefEq(Nat.mul(nat(3), nat(3)), nat(9))).toBe(true);
    expect(env.isDefEq(Bool.not(Bool.not(Bool.true)), Bool.true)).toBe(true);
  });

  it("reduces under binders when comparing", () => {
    const env = prelude();
    expect(env.isDefEq(lam("n", Nat, (n) => Nat.add(n, nat(0))), lam("n", Nat, (n) => n))).toBe(true);
    expect(env.isDefEq(lam("n", Nat, (n) => Nat.add(n, nat(1))), lam("n", Nat, (n) => Nat.succ(n)))).toBe(true);
    expect(env.isDefEq(pi("n", Nat, (n) => Eq(Nat, Nat.add(n, nat(0)), n)), pi("n", Nat, (n) => Eq(Nat, n, n)))).toBe(true);
  });

  it("does not compute where the recursor is stuck on a variable", () => {
    const env = prelude();
    expect(env.isDefEq(lam("n", Nat, (n) => Nat.add(nat(0), n)), lam("n", Nat, (n) => n))).toBe(false);
  });

  it("identifies a function with its eta expansion", () => {
    const env = prelude();
    expect(env.isDefEq(lam("n", Nat, (n) => Nat.succ(n)), Nat.succ)).toBe(true);
    expect(env.isDefEq(Nat.succ, lam("n", Nat, (n) => Nat.succ(n)))).toBe(true);
    expect(env.isDefEq(lam("n", Nat, (n) => Nat.pred(n)), Nat.succ)).toBe(false);
  });

  it("identifies any two proofs of the same proposition", () => {
    const env = prelude();
    const p = env.axiom("p", Prop);
    const h1 = env.axiom("h₁", p);
    const h2 = env.axiom("h₂", p);
    const q = env.axiom("q", Prop);
    const h3 = env.axiom("h₃", q);
    expect(env.isDefEq(h1, h2)).toBe(true);
    expect(env.isDefEq(h1, h3)).toBe(false);
  });

  it("does not identify distinct data, constants or universes", () => {
    const env = prelude();
    expect(env.isDefEq(Bool.true, Bool.false)).toBe(false);
    expect(env.isDefEq(Nat, Bool)).toBe(false);
    expect(env.isDefEq(Prop, Type)).toBe(false);
    const a = env.axiom("a", Nat);
    const b = env.axiom("b", Nat);
    expect(env.isDefEq(a, b)).toBe(false);
  });

  it("never unfolds a theorem, which is harmless because proofs are all equal", () => {
    const env = prelude();
    const t = env.theorem("t", True, True.intro);
    expect(equals(env.whnf(t), t)).toBe(true);
    expect(env.isDefEq(t, True.intro)).toBe(true);
  });
});

describe("reduction", () => {
  it("normalises to numerals and constructors", () => {
    const env = prelude();
    expect(print(env.normalize(Nat.mul(Nat.add(nat(1), nat(2)), nat(4))))).toBe("12");
    expect(print(env.normalize(lam("n", Nat, (n) => Nat.add(n, nat(2)))))).toBe("fun n : Nat => Nat.succ (Nat.succ n)");
    expect(print(env.normalize(Nat.pred(nat(0))))).toBe("0");
  });

  it("stops at weak head normal form when asked", () => {
    const env = prelude();
    expect(print(env.whnf(Nat.add(nat(1), Nat.add(nat(1), nat(1)))), { notation: false })).toMatch(/^Nat\.succ \(/);
  });

  it("refuses to reduce an ill-typed term", () => {
    const omega = lam("x", Nat, (x) => app(x, x));
    expect(rejection(() => prelude().normalize(app(omega, omega)))).toMatch(/function expected/);
  });
});

describe("what the kernel must refuse", () => {
  it.each<[string, (env: Environment) => void]>([
    ["a proof of the wrong proposition", (env) => env.theorem("bad", False, True.intro)],
    ["a false equation", (env) => env.theorem("bad", Eq(Nat, nat(2), nat(3)), Eq.refl(Nat, nat(2)))],
    [
      "an equation that needs induction, claimed by computation",
      (env) => env.theorem("bad", [["n", Nat]], (n) => Eq(Nat, Nat.add(nat(0), n), n), (n) => Eq.refl(Nat, n)),
    ],
    ["a theorem that cites itself", (env) => env.theorem("bad", False, constant("bad"))],
    [
      "a hypothesis used at the wrong type",
      (env) => env.theorem("bad", [["p", Prop], ["q", Prop], ["h", (p) => p]], (_p, q) => q, (_p, _q, h) => h),
    ],
    [
      "swapped arguments",
      (env) =>
        env.theorem(
          "bad",
          [["p", Prop], ["q", Prop], ["hp", (p) => p], ["hq", (_p, q) => q]],
          (p, q) => and(p, q),
          (p, q, hp, hq) => And.intro(p, q, hq, hp),
        ),
    ],
    [
      "a case analysis with a missing case",
      (env) =>
        env.theorem(
          "bad",
          [["p", Prop], ["q", Prop], ["h", (p, q) => or(p, q)]],
          (p) => p,
          (p, q, h) => app(Or.rec, p, q, lam("_", or(p, q), () => p), lam("hp", p, (hp) => hp), h),
        ),
    ],
    [
      "an induction whose step does not prove the next case",
      (env) =>
        env.theorem(
          "bad",
          [["n", Nat]],
          (n) => Eq(Nat, n, nat(0)),
          (n) =>
            Nat.rec(0)(
              lam("k", Nat, (k) => Eq(Nat, k, nat(0))),
              Eq.refl(Nat, nat(0)),
              fun([["k", Nat], ["ih", (k) => Eq(Nat, k, nat(0))]], (_k, ih) => ih),
              n,
            ),
        ),
    ],
    [
      "two unrelated numbers equated as if they were proofs",
      (env) => {
        const a = env.axiom("a", Nat);
        const b = env.axiom("b", Nat);
        env.theorem("bad", Eq(Nat, a, b), Eq.refl(Nat, a));
      },
    ],
    [
      "two different functions equated by eta",
      (env) =>
        env.theorem(
          "bad",
          Eq(arrow(Nat, Nat), Nat.succ, Nat.pred),
          Eq.refl(arrow(Nat, Nat), lam("n", Nat, (n) => Nat.succ(n))),
        ),
    ],
    ["Type inside Type", (env) => env.def("U", Type, Type)],
    [
      "a quantification over Type that claims to stay in Type",
      (env) => env.def("bad", Type, forall([["α", Type]], (α) => arrow(α, α))),
    ],
    [
      "choosing a side of a disjunction as data",
      (env) =>
        env.def(
          "pick",
          [["p", Prop], ["q", Prop], ["h", (p, q) => or(p, q)]],
          Bool,
          (p, q, h) =>
            app(
              constant("Or.rec", 1),
              p,
              q,
              lam("_", or(p, q), () => Bool),
              lam("_", p, () => Bool.true),
              lam("_", q, () => Bool.false),
              h,
            ),
        ),
    ],
    [
      "extracting the witness of an existential as data",
      (env) =>
        env.def(
          "witness",
          [["h", exists("n", Nat, () => True)]],
          Nat,
          (h) =>
            app(
              constant("Exists.rec", 1),
              Nat,
              lam("_", Nat, () => True),
              lam("_", Exists(Nat, lam("_", Nat, () => True)), () => Nat),
              fun([["w", Nat], ["_", True]], (w) => w),
              h,
            ),
        ),
    ],
    [
      "a recursor given too few cases",
      (env) => env.theorem("bad", False, app(Nat.rec(0), lam("_", Nat, () => False), nat(0))),
    ],
    ["a theorem whose statement is data", (env) => env.addTheorem("bad", Nat, nat(0))],
    ["a definition whose value has the wrong type", (env) => env.def("bad", Nat, Bool.true)],
    ["an axiom whose type is not a type", (env) => env.axiom("bad", Nat.zero)],
    ["a name declared twice", (env) => env.axiom("Nat", Type)],
  ])("%s", (_label, action) => {
    const env = prelude();
    const before = env.names().slice();
    expect(() => action(env)).toThrow(TypeCheckError);
    if (_label === "two unrelated numbers equated as if they were proofs") {
      expect(env.has("bad")).toBe(false);
    } else {
      expect(env.names()).toEqual(before);
    }
  });
});

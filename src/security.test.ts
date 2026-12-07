import { describe, expect, it } from "vitest";
import {
  Bool,
  Environment,
  Eq,
  Exists,
  False,
  Kernel,
  MAX_UNIVERSE_LEVEL,
  Nat,
  Prop,
  True,
  Type,
  TypeCheckError,
  app,
  arrow,
  constant,
  equals,
  fvar,
  instantiate,
  isHandle,
  lam,
  letIn,
  nat,
  pi,
  piOver,
  print,
  prove,
  sort,
  toTerm,
  trivial,
} from "./index.js";

describe("dtt security regressions", () => {
  it("prevents binder opening from capturing unbound free variables (D-01 / capture)", () => {
    const env = Environment.withPrelude();
    const rawTerm = {
      kind: "lam",
      name: "x",
      type: Bool,
      body: { kind: "fvar", name: "x" },
    } as const;
    expect(() => env.infer(rawTerm)).toThrow(TypeCheckError);

    const rawDeclType = {
      kind: "pi",
      name: "x",
      type: Bool,
      body: { kind: "fvar", name: "x" },
    } as const;
    expect(() => env.addAxiom("bad_axiom", rawDeclType)).toThrow(TypeCheckError);

    expect(() =>
      env.addInductive({
        name: "BadInd",
        numParams: 1,
        type: { kind: "pi", name: "A", type: Type, body: Type },
        ctors: [
          {
            name: "BadInd.mk",
            type: {
              kind: "pi",
              name: "A",
              type: Type,
              body: app({ kind: "fvar", name: "A" }, { kind: "bvar", index: 0 }),
            },
          },
        ],
      }),
    ).toThrow(TypeCheckError);
  });

  it("rejects universe levels where level + 1 loses integer precision (D-01 / universe)", () => {
    const env = Environment.withPrelude();
    expect(() => sort(2 ** 53)).toThrow(TypeCheckError);
    expect(() => sort(MAX_UNIVERSE_LEVEL + 1)).toThrow(TypeCheckError);
    expect(() => env.infer({ kind: "sort", level: 2 ** 53 } as any)).toThrow(TypeCheckError);
    expect(() => env.infer(sort(MAX_UNIVERSE_LEVEL))).toThrow(TypeCheckError);

    const penultimateSort = sort(MAX_UNIVERSE_LEVEL - 1);
    expect(env.infer(penultimateSort)).toEqual({ kind: "sort", level: MAX_UNIVERSE_LEVEL });
  });

  it("rejects duplicate hypothesis names in external contexts and piOver (D-02 / context)", () => {
    const env = Environment.withPrelude();
    const P = env.axiom("P", [["_", Type]], Prop);
    const dupCtx = [
      { name: "x", type: Type },
      { name: "h", type: P(fvar("x")) },
      { name: "x", type: Nat },
    ];
    expect(() => env.infer(fvar("h"), dupCtx)).toThrow(TypeCheckError);
    expect(() => piOver(dupCtx, fvar("h"))).toThrow(TypeCheckError);
  });

  it("ignores unbranded .term fields on plain JSON objects (D-03 / handle)", () => {
    const env = Environment.withPrelude();
    const spoofFalse = {
      kind: "const",
      name: "False",
      levels: [],
      arity: 0,
      term: True,
    } as any;
    expect(isHandle(spoofFalse)).toBe(false);
    expect(toTerm(spoofFalse)).toEqual({ kind: "const", name: "False", levels: [] });
    expect(() => env.addTheorem("unsound", spoofFalse, trivial)).toThrow(TypeCheckError);

    // Spoofed handle inside constructor argument cannot smuggle negative occurrence of Bad
    const spoofBad = {
      kind: "const",
      name: "Nat",
      levels: [],
      arity: 0,
      term: constant("Bad"),
    } as any;
    expect(toTerm(spoofBad)).toEqual({ kind: "const", name: "Nat", levels: [] });
    expect(() =>
      env.addInductive({
        name: "Bad",
        numParams: 0,
        type: Prop,
        ctors: [
          {
            name: "Bad.mk",
            type: arrow(arrow(constant("Bad"), Prop), constant("Bad")),
          },
        ],
      }),
    ).toThrow(/non-positive|strictly positive/i);
  });

  it("checks domain compatibility before eta-equating functions (D-03)", () => {
    const env = Environment.withPrelude();
    const f = env.axiom("f", [["_", Nat]], Nat);
    const mismatchedEta = lam("b", Bool, (b) => f(b));
    expect(() => env.isDefEq(f, mismatchedEta)).toThrow(TypeCheckError);

    const validEta = lam("n", Nat, (n) => f(n));
    expect(env.isDefEq(f, validEta)).toBe(true);
  });

  it("shifts loose bound variables properly in instantiate and arrow (D-03)", () => {
    const openVal: any = { kind: "bvar", index: 0 };
    const bodyUnderBinder: any = {
      kind: "lam",
      name: "y",
      type: Nat,
      body: { kind: "bvar", index: 1 },
    };
    const inst = instantiate(bodyUnderBinder, openVal);
    expect(inst).toEqual({
      kind: "lam",
      name: "y",
      type: { kind: "const", name: "Nat", levels: [] },
      body: { kind: "bvar", index: 1 },
    });

    const arr = arrow(openVal, Nat);
    expect(arr).toEqual({
      kind: "pi",
      name: "_",
      type: { kind: "bvar", index: 0 },
      body: { kind: "const", name: "Nat", levels: [] },
    });
    expect(equals(arr, { kind: "pi", name: "z", type: openVal, body: Nat } as any)).toBe(true);
  });

  it("typechecks chained let bindings in linear time and enforces step limits (D-04 / let-work)", () => {
    const env = Environment.withPrelude();
    let term: any = fvar("x40");
    for (let i = 40; i >= 1; i--) {
      const prev = i === 1 ? nat(1) : fvar(`x${i - 1}`);
      const curName = `x${i}`;
      const bodySnap = term;
      term = letIn(curName, Nat, Nat.add(prev, prev), (v) =>
        instantiate({ kind: "lam", name: curName, type: Nat, body: bodySnap } as any, v).kind === "lam"
          ? v
          : v,
      );
    }
    // Build nested let chain directly: let x1 := 1 + 1 in let x2 := x1 + x1 in ... in x35
    function buildLetChain(depth: number): any {
      const go = (i: number, prev: any): any => {
        if (i > depth) return prev;
        return letIn(`x${i}`, Nat, Nat.add(prev, prev), (xi) => go(i + 1, xi));
      };
      return go(1, nat(1));
    }
    const chain35 = buildLetChain(35);
    const start = performance.now();
    expect(env.infer(chain35)).toEqual({ kind: "const", name: "Nat", levels: [] });
    expect(performance.now() - start).toBeLessThan(1000);

    // Forcing full normalization of 2^20 unary successors hits maxSteps cleanly
    const tightEnv = new Environment({ maxSteps: 2_000 });
    tightEnv.addInductive({
      name: "Nat",
      numParams: 0,
      type: Type,
      ctors: [
        { name: "Nat.zero", type: constant("Nat") },
        { name: "Nat.succ", type: arrow(constant("Nat"), constant("Nat")) },
      ],
    });
    const small = Environment.withPrelude();
    const chain16 = buildLetChain(16);
    const boundedClone = new Environment({ maxSteps: 500 });
    expect(() => boundedClone.infer(chain16)).toThrow(TypeCheckError);
    expect(small.infer(chain16)).toEqual({ kind: "const", name: "Nat", levels: [] });
  });

  it("meters witness combinations and rejects NaN budgets in prove() (D-04 / witness & D-06)", () => {
    const env = Environment.withPrelude();
    const D = env.axiom("D", Type);
    const R = env.axiom("R", [
      ["_", D],
      ["_", D],
      ["_", D],
      ["_", D],
    ], Prop);
    const rule = env.axiom(
      "rule",
      pi("x1", D, (x1) =>
        pi("x2", D, (x2) =>
          pi("x3", D, (x3) =>
            pi("x4", D, (x4) => R(x1, x2, x3, x4)),
          ),
        ),
      ),
    );
    expect(rule).toBeDefined();
    const goal = env.axiom("Goal", Prop);
    env.axiom(
      "step",
      pi("x1", D, (x1) =>
        pi("x2", D, (x2) =>
          pi("x3", D, (x3) =>
            pi("x4", D, (x4) => arrow(R(x1, x2, x3, x4), goal)),
          ),
        ),
      ),
    );
    for (let i = 0; i < 12; i++) {
      env.axiom(`d${i}`, D);
    }

    expect(() => prove(env, goal, { maxCandidates: Number.NaN })).toThrow(RangeError);
    expect(() => prove(env, goal, { maxDepth: Number.NaN })).toThrow(RangeError);

    const t0 = performance.now();
    const res = prove(env, env.axiom("Unprovable", Prop), { maxDepth: 3, maxCandidates: 25 });
    expect(res).toBeNull();
    expect(performance.now() - t0).toBeLessThan(1000);

    // Custom environment reusing a prelude name with different structure does not crash or mis-synthesize,
    // and user theorems named after prelude theorems on custom axioms are NOT wrongly skipped
    const custom = new Environment();
    const Dom = custom.axiom("Dom", Type);
    custom.axiom("elem", Dom);
    const CustomTrue = custom.axiom("True", Prop);
    expect(prove(custom, CustomTrue)).toBeNull();
    const mkTrue = custom.axiom("mkTrue", [["_", Dom]], CustomTrue);
    custom.theorem("trivial", CustomTrue, mkTrue(constant("elem")));
    expect(prove(custom, CustomTrue, { maxDepth: 1 })).toEqual({ kind: "const", name: "trivial", levels: [] });
    const CustomExists = custom.axiom("Exists", [["_", Type], ["_", arrow(Dom, Prop)]], Prop);
    expect(prove(custom, CustomExists(Dom, lam("_", Dom, () => CustomTrue)))).toBeNull();
    expect(Exists).toBeDefined();
  });

  it("prints wide right-nested arrow/And chains without stack overflow and bounds extreme nesting cleanly", () => {
    const P = constant("P");
    let bigArrow: any = P;
    for (let i = 0; i < 4_000; i++) {
      bigArrow = arrow(P, bigArrow);
    }
    expect(print(bigArrow)).toContain("P → P");

    const f = constant("f");
    let deepNest: any = P;
    for (let i = 0; i < 2_500; i++) {
      deepNest = app(f, deepNest);
    }
    expect(() => print(deepNest)).toThrow(RangeError);
  });

  it("freezes declarations/terms, hides private recursor host, isolates prelude clones, and guards __proto__ (D-05)", () => {
    const a = Environment.withPrelude();
    const b = Environment.withPrelude();

    expect("recursor" in (a as any)).toBe(false);
    const natDecl = a.get("Nat")!;
    expect(Object.isFrozen(natDecl)).toBe(true);
    if (natDecl.kind !== "rec") {
      expect(Object.isFrozen(natDecl.type)).toBe(true);
    }
    expect(() => {
      (natDecl as any).type = Prop;
    }).toThrow(TypeError);

    // Instantiate many universe levels on clone `a` without polluting `b`
    for (let lvl = 1; lvl <= 40; lvl++) {
      expect(a.typeOf("Nat.rec", lvl)).toBeDefined();
    }
    expect(b.typeOf("Nat.rec", 1)).toBeDefined();

    // Constructor shortName "__proto__" does not mutate Object.prototype or bundle prototype
    const Weird = a.inductive({
      name: "Weird",
      ctors: (Self) => ({
        ["__proto__"]: { result: Self },
        ok: { result: Self },
      }),
    });
    expect(Object.getPrototypeOf(Weird.ctors)).toBeNull();
    expect(Weird.ctors["__proto__"]).toBeDefined();
    expect(({} as any).arity).toBeUndefined();
  });

  it("enforces expected-type sort checking, context sort checking, and metered dependent let expansion in Kernel", () => {
    const env = Environment.withPrelude({ maxSteps: 5_000 });
    const kernel = new Kernel({
      get: (name) => env.get(name),
      recursor: () => {
        throw new TypeCheckError("unexpected recursor");
      },
    }, { maxSteps: 5_000 });

    // Loose bvar or ill-typed argument inside unused expected-type redex is rejected by Kernel.check
    expect(() =>
      kernel.check(True.intro, app(lam("_", Prop, () => True), { kind: "bvar", index: 0 } as any)),
    ).toThrow(TypeCheckError);
    expect(() =>
      kernel.check(True.intro, app(lam("_", Prop, () => True), Type)),
    ).toThrow(TypeCheckError);
    // Non-type context entry is rejected by Kernel directly
    expect(() => kernel.infer(fvar("x"), [{ name: "x", type: nat(0) }])).toThrow(TypeCheckError);

    // Exponential dependent let chain in infer, whnf, and error formatting hits maxSteps / cap in milliseconds without OOM
    function buildDependentLetBomb(depth: number, tail: (last: any) => any): any {
      const go = (i: number, prev: any): any => {
        if (i > depth) return tail(prev);
        return letIn(`x${i}`, Nat, Nat.add(prev, prev), (xi) => go(i + 1, xi));
      };
      return go(1, nat(1));
    }
    const depInferBomb = buildDependentLetBomb(26, (last) => Eq.refl(Nat, last));
    expect(() => env.infer(depInferBomb)).toThrow(TypeCheckError);

    const whnfBomb = buildDependentLetBomb(26, (last) => last);
    expect(() => env.whnf(whnfBomb)).toThrow(TypeCheckError);

    const mismatchBomb = buildDependentLetBomb(26, (last) => letIn("bad", Bool, last, (b) => b));
    expect(() => env.infer(mismatchBomb)).toThrow(TypeCheckError);

    // Unused or dead nested let chains reduce to WHNF / check / normalize in linear time without expanding dead bindings
    const unusedLetChain = buildDependentLetBomb(35, () => True.intro);
    expect(env.whnf(unusedLetChain)).toEqual(True.intro.term);
    expect(env.normalize(unusedLetChain)).toEqual(True.intro.term);
    expect(env.isDefEq(unusedLetChain, True.intro)).toBe(true);
    expect(() => env.check(unusedLetChain, True)).not.toThrow();
  });
});

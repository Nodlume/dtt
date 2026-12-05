import { describe, expect, expectTypeOf, it } from "vitest";
import {
  And,
  Bool,
  Environment,
  Eq,
  Exists,
  False,
  Iff,
  Nat,
  Not,
  Or,
  Prod,
  Prop,
  Sigma,
  True,
  Type,
  absurd,
  and,
  app,
  arrow,
  congrArg,
  constSym,
  constant,
  ctor,
  eq,
  equals,
  exists,
  fnSym,
  forall,
  fun,
  iff,
  lam,
  largeRecSym,
  nat,
  neq,
  not,
  or,
  pi,
  prelude,
  print,
  rfl,
  smallRecSym,
  toTerm,
  trivial,
  varSym,
} from "./index.js";
import type { ConstSym, FVar, FnSym, LargeRecSym, SmallRecSym, Term } from "./index.js";

describe("typed symbol and recursor handles", () => {
  it("constructs ConstSym, FnSym, VarSym, LargeRecSym and SmallRecSym handles", () => {
    const c = constSym("Person");
    expect(c.arity).toBe(0);
    expect(c.kind).toBe("const");
    expect(c.name).toBe("Person");
    expect(toTerm(c)).toEqual(constant("Person"));

    const f = fnSym("pair", 2);
    expect(f.arity).toBe(2);
    expect(f.name).toBe("pair");
    expect(toTerm(f)).toEqual(constant("pair"));
    expect(f(nat(1), nat(2))).toEqual(app(constant("pair"), nat(1), nat(2)));

    const v = varSym("flex");
    expect(v.name).toBe("flex");
    expect(v()).toEqual(constant("flex"));
    expect(v(nat(1), nat(2), nat(3))).toEqual(app(constant("flex"), nat(1), nat(2), nat(3)));

    const lr = largeRecSym("My.rec", 3);
    expect(lr.largeElim).toBe(true);
    expect(lr.arity).toBe(3);
    expect(lr.at(0)).toEqual(constant("My.rec", 0));
    expect(lr(1)).toBe(lr(1)); // cached per universe level
    expect(lr(1)(nat(0), nat(1), nat(2))).toEqual(app(constant("My.rec", 1), nat(0), nat(1), nat(2)));

    const sr = smallRecSym("PropOnly.rec", 2);
    expect(sr.largeElim).toBe(false);
    expect(sr.arity).toBe(2);
    expect(sr(nat(0), nat(1))).toEqual(app(constant("PropOnly.rec"), nat(0), nat(1)));
  });

  it("enforces runtime argument counts and valid universe levels when called dynamically", () => {
    const binary = fnSym("binary", 2) as unknown as (...args: Term[]) => Term;
    expect(() => binary(nat(1))).toThrow(TypeError);
    expect(() => binary(nat(1), nat(2), nat(3))).toThrow(/"binary" expects 2 arguments, got 3/);

    const unary = fnSym("unary", 1) as unknown as (...args: Term[]) => Term;
    expect(() => unary()).toThrow(/"unary" expects 1 argument, got 0/);

    expect(() => fnSym("bad", 0)).toThrow(RangeError);
    expect(() => largeRecSym("bad.rec", 0)).toThrow(RangeError);
    expect(() => Nat.rec(-1)).toThrow(TypeError);
    expect(() => Nat.rec(1.5)).toThrow(TypeError);
  });

  it("allows FnSym handles to be both called directly and passed unapplied as first-class terms", () => {
    const env = Environment.withPrelude();
    const applied = Nat.succ(nat(3));
    expect(print(env.normalize(applied))).toBe("4");

    // `Nat.succ` (`FnSym<1>`) passed unapplied as the 5th argument `f : Nat -> Nat` to `congrArg`:
    const proof = congrArg(Nat, Nat, Nat.add(nat(1), nat(1)), nat(2), Nat.succ, Eq.refl(Nat, nat(2)));
    const goal = Eq(Nat, Nat.succ(Nat.add(nat(1), nat(1))), nat(3));
    expect(env.hasType(proof, goal)).toBe(true);
  });
});

describe("multi-binder telescopes and logical notation helpers", () => {
  it("builds dependent forall, fun and exists telescopes equivalent to nested single binders", () => {
    const polyRefl = forall(
      [
        ["α", Type],
        ["x", (α) => α],
      ],
      (α, x) => Eq(α, x, x),
    );
    expect(equals(polyRefl, pi("α", Type, (α) => pi("x", α, (x) => Eq(α, x, x))))).toBe(true);

    const polyId = fun(
      [
        ["α", Type],
        ["x", (α) => α],
      ],
      (_α, x) => x,
    );
    expect(equals(polyId, lam("α", Type, (α) => lam("x", α, (x) => x)))).toBe(true);

    const env = Environment.withPrelude();
    expect(env.hasType(polyId, forall([["α", Type], ["x", (α) => α]], (α) => α))).toBe(true);

    const exSingle = exists("n", Nat, (n) => Eq(Nat, n, nat(0)));
    const exMulti = exists(
      [
        ["n", Nat],
        ["m", Nat],
      ],
      (n, m) => Eq(Nat, n, m),
    );
    expect(print(exSingle)).toBe("∃ n : Nat, Eq Nat n 0");
    expect(print(exMulti)).toBe("∃ n : Nat, ∃ m : Nat, Eq Nat n m");
  });

  it("supports 6+ dependent binders and logical connective helpers", () => {
    const env = Environment.withPrelude();
    const sixArgEq = env.theorem(
      "six_arg_trans",
      [
        ["α", Type],
        ["a", (α) => α],
        ["b", (α) => α],
        ["c", (α) => α],
        ["h1", (α, a, b) => eq(α, a, b)],
        ["h2", (α, _a, b, c) => eq(α, b, c)],
      ],
      (α, a, _b, c) => eq(α, a, c),
      (α, a, b, c, h1, h2) => Eq.trans(α, a, b, c, h1, h2),
    );
    expect(sixArgEq.arity).toBe(6);

    const P = env.axiom("P", Prop);
    const Q = env.axiom("Q", Prop);
    const R = env.axiom("R", Prop);
    expect(equals(and(P, Q, R), And(P, And(Q, R)))).toBe(true);
    expect(equals(or(P, Q, R), Or(P, Or(Q, R)))).toBe(true);
    expect(equals(not(P), Not(P))).toBe(true);
    expect(equals(iff(P, Q), Iff(P, Q))).toBe(true);
    expect(equals(neq(Nat, nat(0), nat(1)), Not(Eq(Nat, nat(0), nat(1))))).toBe(true);
  });

  it("exposes every prelude handle individually and through the prelude namespace", () => {
    expect(prelude.Nat).toBe(Nat);
    expect(prelude.Bool).toBe(Bool);
    expect(prelude.Eq).toBe(Eq);
    expect(prelude.And).toBe(And);
    expect(prelude.Or).toBe(Or);
    expect(prelude.Iff).toBe(Iff);
    expect(prelude.Not).toBe(Not);
    expect(prelude.True).toBe(True);
    expect(prelude.False).toBe(False);
    expect(prelude.Exists).toBe(Exists);
    expect(prelude.Prod).toBe(Prod);
    expect(prelude.Sigma).toBe(Sigma);
    expect(prelude.rfl).toBe(rfl);
    expect(prelude.absurd).toBe(absurd);
    expect(prelude.congrArg).toBe(congrArg);
    expect(prelude.trivial).toBe(trivial);
  });
});

describe("compile-time type safety", () => {
  it("enforces symbol arities, recursor universe levels, and dependent callback types at compile time", () => {
    const env = Environment.withPrelude();

    // Prelude handle types
    expectTypeOf(Nat.zero).toMatchTypeOf<ConstSym>();
    expectTypeOf(Nat.succ).toEqualTypeOf<FnSym<1>>();
    expectTypeOf(Nat.add).toEqualTypeOf<FnSym<2>>();
    expectTypeOf(Nat.mul).toEqualTypeOf<FnSym<2>>();
    expectTypeOf(Nat.pred).toEqualTypeOf<FnSym<1>>();
    expectTypeOf(Nat.rec).toEqualTypeOf<LargeRecSym<4>>();

    expectTypeOf(Eq.refl).toEqualTypeOf<FnSym<2>>();
    expectTypeOf(Eq.subst).toEqualTypeOf<FnSym<6>>();
    expectTypeOf(Eq.symm).toEqualTypeOf<FnSym<4>>();
    expectTypeOf(Eq.trans).toEqualTypeOf<FnSym<6>>();
    expectTypeOf(Eq.rec).toEqualTypeOf<LargeRecSym<6>>();

    expectTypeOf(And.intro).toEqualTypeOf<FnSym<4>>();
    expectTypeOf(And.left).toEqualTypeOf<FnSym<3>>();
    expectTypeOf(And.right).toEqualTypeOf<FnSym<3>>();
    expectTypeOf(And.rec).toEqualTypeOf<LargeRecSym<5>>();

    expectTypeOf(Or.inl).toEqualTypeOf<FnSym<3>>();
    expectTypeOf(Or.inr).toEqualTypeOf<FnSym<3>>();
    expectTypeOf(Or.elim).toEqualTypeOf<FnSym<6>>();
    expectTypeOf(Or.rec).toEqualTypeOf<SmallRecSym<6>>();
    expectTypeOf(Exists.rec).toEqualTypeOf<SmallRecSym<5>>();

    // User declaration handles
    const c0 = env.axiom("c0", Nat);
    const f1 = env.def("f1", [["n", Nat]], Nat, (n) => {
      expectTypeOf(n).toEqualTypeOf<FVar>();
      return Nat.succ(n);
    });
    const thm2 = env.theorem(
      "thm2",
      [
        ["n", Nat],
        ["m", Nat],
      ],
      (n, m) => Eq(Nat, Nat.add(n, m), Nat.add(n, m)),
      (n, m) => Eq.refl(Nat, Nat.add(n, m)),
    );
    const Le = env.inductive({
      name: "Le",
      universe: Prop,
      params: [["n", Nat]],
      indices: [["_", Nat]],
      ctors: (Self, n) => {
        expectTypeOf(Self).toEqualTypeOf<FnSym<2>>();
        expectTypeOf(n).toEqualTypeOf<FVar>();
        return {
          refl: { result: Self(n, n) },
          step: ctor(
            [
              ["m", Nat],
              ["h", (m) => Self(n, m)],
            ],
            (m) => Self(n, Nat.succ(m)),
          ),
        };
      },
    });

    expectTypeOf(c0).toEqualTypeOf<ConstSym>();
    expectTypeOf(f1).toEqualTypeOf<FnSym<1>>();
    expectTypeOf(thm2).toEqualTypeOf<FnSym<2>>();
    expectTypeOf(Le.refl).toEqualTypeOf<FnSym<1>>();
    expectTypeOf(Le.step).toEqualTypeOf<FnSym<3>>();
    expectTypeOf(Le.rec).toEqualTypeOf<SmallRecSym<6>>();

    // Passing FnSym unapplied as a TermInput compiles cleanly.
    const validCongr = congrArg(Nat, Nat, nat(1), nat(1), Nat.succ, Eq.refl(Nat, nat(1)));
    expectTypeOf(validCongr).toEqualTypeOf<Term>();

    // Arity errors on prelude handles
    // @ts-expect-error 0-ary ConstSym is not callable
    const _badConstCall = () => Nat(nat(0));
    // @ts-expect-error Nat.succ expects 1 argument, got 0
    const _badSucc0 = () => Nat.succ();
    // @ts-expect-error Nat.succ expects 1 argument, got 2
    const _badSucc2 = () => Nat.succ(nat(0), nat(1));
    // @ts-expect-error Nat.add expects 2 arguments, got 1
    const _badAdd1 = () => Nat.add(nat(1));
    // @ts-expect-error Nat.add expects 2 arguments, got 3
    const _badAdd3 = () => Nat.add(nat(1), nat(2), nat(3));
    // @ts-expect-error And.intro expects 4 arguments, got 2
    const _badAndIntro = () => And.intro(True, True);
    // @ts-expect-error Eq expects 3 arguments, got 2
    const _badEq2 = () => Eq(Nat, nat(0));
    // @ts-expect-error Eq.refl expects 2 arguments, got 1
    const _badEqRefl1 = () => Eq.refl(Nat);

    // Arity errors on user handles
    // @ts-expect-error 0-ary axiom handle is not callable
    const _badUserConst = () => c0(nat(0));
    // @ts-expect-error f1 expects 1 argument, got 2
    const _badUserDef = () => f1(nat(0), nat(1));
    // @ts-expect-error thm2 expects 2 arguments, got 1
    const _badUserThm = () => thm2(nat(0));
    // @ts-expect-error Le.step expects 3 arguments, got 2
    const _badUserCtor = () => Le.step(nat(0), nat(1));

    // LargeRecSym vs SmallRecSym compile-time distinctions
    // @ts-expect-error Nat.rec requires a numeric universe level first, not a motive Term
    const _badNatRecNoLevel = () => Nat.rec(lam("_", Nat, () => Nat), nat(0), fun([["k", Nat], ["ih", Nat]], (_k, ih) => ih), nat(0));
    // @ts-expect-error Nat.rec(0) expects 4 arguments, got 2
    const _badNatRecArity = () => Nat.rec(0)(lam("_", Nat, () => Prop), True.intro);
    // @ts-expect-error Uninstantiated LargeRecSym cannot be passed as a TermInput without a universe level
    const _badNatRecUnapplied = () => env.infer(Nat.rec);
    // @ts-expect-error Or.rec is SmallRecSym<6>: takes 6 TermInputs, not a numeric universe level
    const _badOrRecLevel = () => Or.rec(0);
    // @ts-expect-error Exists.rec is SmallRecSym<5>: rejects universe level
    const _badExistsRecLevel = () => Exists.rec(1);
    // @ts-expect-error Le.rec is SmallRecSym<6>: rejects universe level
    const _badLeRecLevel = () => Le.rec(0);

    expect([
      _badConstCall,
      _badSucc0,
      _badSucc2,
      _badAdd1,
      _badAdd3,
      _badAndIntro,
      _badEq2,
      _badEqRefl1,
      _badUserConst,
      _badUserDef,
      _badUserThm,
      _badUserCtor,
      _badNatRecNoLevel,
      _badNatRecArity,
      _badNatRecUnapplied,
      _badOrRecLevel,
      _badExistsRecLevel,
      _badLeRecLevel,
    ]).toHaveLength(18);
  });
});

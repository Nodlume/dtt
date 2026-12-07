/**
 * Standard prelude: typed handles for the core logic, quantifier, equality,
 * natural-number, boolean, and pair declarations, plus `registerPrelude`, which
 * defines and kernel-checks those declarations in an `Environment`.
 *
 * Each handle is built from a name and an arity alone, so the handles exist at
 * module load and can be used to write terms (including the proofs inside
 * `registerPrelude`) before any environment is set up. Terms built from them
 * refer to declarations by name, which `registerPrelude` installs.
 *
 * Arity type parameters count every argument, including those Lean 4 would make
 * implicit. `LargeRecSym` recursors take a universe level before their arguments
 * (this file passes `0` for `Prop` motives and `1` for `Type` motives, as in
 * `Nat.rec(1)(…)`); `SmallRecSym` recursors are applied directly and back the
 * `Prop`-only eliminators of `Or` and `Exists`.
 */
import type { Environment } from "./env.js";
import {
  Prop,
  Type,
  app,
  arrow,
  constSym,
  ctor,
  exists,
  fnSym,
  forall,
  fun,
  lam,
  largeRecSym,
  nat,
  not,
  smallRecSym,
} from "./term.js";
import type { ConstSym, FnSym, LargeRecSym, SmallRecSym } from "./term.js";

// ── Typed Prelude Handles ───────────────────────────────────────────────────

/**
 * Handle shape for `True`: the proposition as a constant, its single
 * constructor `intro`, and a large recursor (motive, `intro` case, major premise).
 */
export interface TrueBundle extends ConstSym {
  readonly intro: ConstSym;
  readonly rec: LargeRecSym<3>;
}

/**
 * Handle shape for `False`: the proposition as a constant, `elim (C : Prop) (h : False) : C`,
 * and a large recursor (motive, major premise). `False` has no constructors, so
 * there is no constructor handle.
 */
export interface FalseBundle extends ConstSym {
  readonly elim: FnSym<2>;
  readonly rec: LargeRecSym<2>;
}

/**
 * Handle shape for `And a b`. `intro` takes `(a, b, ha, hb)`; `left` and `right`
 * take `(a, b, h)`; the large `rec` takes `(a, b, motive, minor, h)`, where the
 * minor premise receives both component proofs.
 */
export interface AndBundle extends FnSym<2> {
  readonly intro: FnSym<4>;
  readonly left: FnSym<3>;
  readonly right: FnSym<3>;
  readonly rec: LargeRecSym<5>;
}

/**
 * Handle shape for `Or a b`. `inl` and `inr` take `(a, b, h)`; `elim` takes
 * `(a, b, c, h, left, right)`; `rec` is a small recursor applied directly as
 * `(a, b, motive, left, right, h)`, because `Or` eliminates only into `Prop`.
 */
export interface OrBundle extends FnSym<2> {
  readonly inl: FnSym<3>;
  readonly inr: FnSym<3>;
  readonly elim: FnSym<6>;
  readonly rec: SmallRecSym<6>;
}

/**
 * Handle shape for `Iff a b`. `intro` takes `(a, b, mp, mpr)`; `mp` and `mpr`
 * take `(a, b, h)` and return the forward and backward implications; the large
 * `rec` takes `(a, b, motive, minor, h)`.
 */
export interface IffBundle extends FnSym<2> {
  readonly intro: FnSym<4>;
  readonly mp: FnSym<3>;
  readonly mpr: FnSym<3>;
  readonly rec: LargeRecSym<5>;
}

/**
 * Handle shape for `Exists α p`. `intro` takes `(α, p, w, h)` with `h : p w`;
 * `elim` takes `(α, p, b, h₁, h₂)`; `rec` is a small recursor applied directly
 * as `(α, p, motive, minor, h)`, because `Exists` is declared without large elimination.
 */
export interface ExistsBundle extends FnSym<2> {
  readonly intro: FnSym<4>;
  readonly elim: FnSym<5>;
  readonly rec: SmallRecSym<5>;
}

/**
 * Handle shape for `Eq α a b`. `refl` takes `(α, a)`; `subst` takes
 * `(α, motive, a, b, h₁, h₂)`; `symm` takes `(α, a, b, h)`; `trans` takes
 * `(α, a, b, c, h₁, h₂)`. The large `rec` takes `(α, a, motive, refl case, b, h)`,
 * with the index `b` and the equality proof last.
 */
export interface EqBundle extends FnSym<3> {
  readonly refl: FnSym<2>;
  readonly subst: FnSym<6>;
  readonly symm: FnSym<4>;
  readonly trans: FnSym<6>;
  readonly rec: LargeRecSym<6>;
}

/**
 * Handle shape for `Nat`: constructors `zero` and `succ`, the definitions `add`,
 * `mul` (both recursing on the second argument), and `pred` (`pred zero = zero`),
 * and a large recursor `(motive, zero case, succ case, n)` whose succ case
 * receives the predecessor and the recursive result.
 */
export interface NatBundle extends ConstSym {
  readonly zero: ConstSym;
  readonly succ: FnSym<1>;
  readonly add: FnSym<2>;
  readonly mul: FnSym<2>;
  readonly pred: FnSym<1>;
  readonly rec: LargeRecSym<4>;
}

/**
 * Handle shape for `Bool`: constructors `false` and `true` (declared in that
 * order), the definition `not`, and a large recursor
 * `(motive, false case, true case, b)`.
 */
export interface BoolBundle extends ConstSym {
  readonly false: ConstSym;
  readonly true: ConstSym;
  readonly not: FnSym<1>;
  readonly rec: LargeRecSym<4>;
}

/**
 * Handle shape for `Prod α β`. `mk` takes `(α, β, fst, snd)`; the projections
 * `fst` and `snd` take `(α, β, p)`; the large `rec` takes `(α, β, motive, minor, p)`.
 */
export interface ProdBundle extends FnSym<2> {
  readonly mk: FnSym<4>;
  readonly fst: FnSym<3>;
  readonly snd: FnSym<3>;
  readonly rec: LargeRecSym<5>;
}

/**
 * Handle shape for `Sigma α β` with `β : α → Type`. Arities match `ProdBundle`,
 * but the second component's type depends on the first: `snd` returns
 * `β (fst α β p)`.
 */
export interface SigmaBundle extends FnSym<2> {
  readonly mk: FnSym<4>;
  readonly fst: FnSym<3>;
  readonly snd: FnSym<3>;
  readonly rec: LargeRecSym<5>;
}

/** Unit proposition `True : Prop` with `True.intro` and `True.rec`. */
export const True: TrueBundle = Object.freeze(
  Object.assign(constSym("True"), {
    intro: constSym("True.intro"),
    rec: largeRecSym("True.rec", 3),
  }),
);

/** Empty proposition `False : Prop` with `False.elim` and `False.rec`. */
export const False: FalseBundle = Object.freeze(
  Object.assign(constSym("False"), {
    elim: fnSym("False.elim", 2),
    rec: largeRecSym("False.rec", 2),
  }),
);

/** Propositional negation `Not (a : Prop) : Prop := a → False`. */
export const Not: FnSym<1> = Object.freeze(fnSym("Not", 1));

/** Conjunction `And (a b : Prop) : Prop` with `.intro`, `.left`, `.right`, and `.rec`. */
export const And: AndBundle = Object.freeze(
  Object.assign(fnSym("And", 2), {
    intro: fnSym("And.intro", 4),
    left: fnSym("And.left", 3),
    right: fnSym("And.right", 3),
    rec: largeRecSym("And.rec", 5),
  }),
);

/** Disjunction `Or (a b : Prop) : Prop` with `.inl`, `.inr`, `.elim`, and `Prop`-only `.rec`. */
export const Or: OrBundle = Object.freeze(
  Object.assign(fnSym("Or", 2), {
    inl: fnSym("Or.inl", 3),
    inr: fnSym("Or.inr", 3),
    elim: fnSym("Or.elim", 6),
    rec: smallRecSym("Or.rec", 6),
  }),
);

/** Bi-implication `Iff (a b : Prop) : Prop` with `.intro`, `.mp`, `.mpr`, and `.rec`. */
export const Iff: IffBundle = Object.freeze(
  Object.assign(fnSym("Iff", 2), {
    intro: fnSym("Iff.intro", 4),
    mp: fnSym("Iff.mp", 3),
    mpr: fnSym("Iff.mpr", 3),
    rec: largeRecSym("Iff.rec", 5),
  }),
);

/** Canonical proof `trivial : True := True.intro`. */
export const trivial: ConstSym = Object.freeze(constSym("trivial"));

/** Ex falso from contradiction: `absurd (a b : Prop) (h₁ : a) (h₂ : ¬a) : b`. */
export const absurd: FnSym<4> = Object.freeze(fnSym("absurd", 4));

/** Existential quantifier `Exists (α : Type) (p : α → Prop) : Prop` with `.intro`, `.elim`, and `Prop`-only `.rec`. */
export const Exists: ExistsBundle = Object.freeze(
  Object.assign(fnSym("Exists", 2), {
    intro: fnSym("Exists.intro", 4),
    elim: fnSym("Exists.elim", 5),
    rec: smallRecSym("Exists.rec", 5),
  }),
);

/** Propositional equality `Eq (α : Type) (a b : α) : Prop` with `.refl`, `.subst`, `.symm`, `.trans`, and `.rec`. */
export const Eq: EqBundle = Object.freeze(
  Object.assign(fnSym("Eq", 3), {
    refl: fnSym("Eq.refl", 2),
    subst: fnSym("Eq.subst", 6),
    symm: fnSym("Eq.symm", 4),
    trans: fnSym("Eq.trans", 6),
    rec: largeRecSym("Eq.rec", 6),
  }),
);

/** Reflexivity shorthand `rfl (α : Type) (a : α) : Eq α a a`. */
export const rfl: FnSym<2> = Object.freeze(fnSym("rfl", 2));

/** Congruence of equality: `congrArg (α β : Type) (a₁ a₂ : α) (f : α → β) (h : Eq α a₁ a₂) : Eq β (f a₁) (f a₂)`. */
export const congrArg: FnSym<6> = Object.freeze(fnSym("congrArg", 6));

/** Unary natural numbers `Nat : Type` with `.zero`, `.succ`, `.add`, `.mul`, `.pred`, and `.rec`. */
export const Nat: NatBundle = Object.freeze(
  Object.assign(constSym("Nat"), {
    zero: constSym("Nat.zero"),
    succ: fnSym("Nat.succ", 1),
    add: fnSym("Nat.add", 2),
    mul: fnSym("Nat.mul", 2),
    pred: fnSym("Nat.pred", 1),
    rec: largeRecSym("Nat.rec", 4),
  }),
);

/** Booleans `Bool : Type` with `.false`, `.true`, `.not`, and `.rec`. */
export const Bool: BoolBundle = Object.freeze(
  Object.assign(constSym("Bool"), {
    false: constSym("Bool.false"),
    true: constSym("Bool.true"),
    not: fnSym("Bool.not", 1),
    rec: largeRecSym("Bool.rec", 4),
  }),
);

/** Non-dependent pair `Prod (α β : Type) : Type` with `.mk`, `.fst`, `.snd`, and `.rec`. */
export const Prod: ProdBundle = Object.freeze(
  Object.assign(fnSym("Prod", 2), {
    mk: fnSym("Prod.mk", 4),
    fst: fnSym("Prod.fst", 3),
    snd: fnSym("Prod.snd", 3),
    rec: largeRecSym("Prod.rec", 5),
  }),
);

/** Dependent pair `Sigma (α : Type) (β : α → Type) : Type` with `.mk`, `.fst`, `.snd`, and `.rec`. */
export const Sigma: SigmaBundle = Object.freeze(
  Object.assign(fnSym("Sigma", 2), {
    mk: fnSym("Sigma.mk", 4),
    fst: fnSym("Sigma.fst", 3),
    snd: fnSym("Sigma.snd", 3),
    rec: largeRecSym("Sigma.rec", 5),
  }),
);

/** Namespace bundling all standard prelude handles. */
export const prelude = Object.freeze({
  True,
  False,
  Not,
  And,
  Or,
  Iff,
  trivial,
  absurd,
  Exists,
  Eq,
  rfl,
  congrArg,
  Nat,
  Bool,
  Prod,
  Sigma,
});

// ── Programmatic Kernel-Verified Prelude Registration ───────────────────────

/**
 * Installs and kernel-checks every standard logic, equality, arithmetic, boolean, and pair
 * declaration onto an empty `Environment`, with zero axioms.
 *
 * Names and argument orders follow Lean 4 core with all implicit arguments explicit:
 * `And.intro(a, b, ha, hb)` corresponds to `@And.intro a b ha hb` in Lean 4.
 */
export function registerPrelude(env: Environment): void {
  // Propositional logic
  env.inductive({
    name: "True",
    universe: Prop,
    largeElim: true,
    ctors: () => ({ intro: {} }),
  });

  env.inductive({
    name: "False",
    universe: Prop,
  });

  env.def("Not", [["a", Prop]], Prop, (a) => arrow(a, False));

  env.inductive({
    name: "And",
    params: [
      ["a", Prop],
      ["b", Prop],
    ],
    universe: Prop,
    largeElim: true,
    ctors: (_And, a, b) => ({
      intro: {
        fields: [
          ["left", a],
          ["right", b],
        ],
      },
    }),
  });

  env.inductive({
    name: "Or",
    params: [
      ["a", Prop],
      ["b", Prop],
    ],
    universe: Prop,
    ctors: (_Or, a, b) => ({
      inl: { fields: [["h", a]] },
      inr: { fields: [["h", b]] },
    }),
  });

  env.inductive({
    name: "Iff",
    params: [
      ["a", Prop],
      ["b", Prop],
    ],
    universe: Prop,
    largeElim: true,
    ctors: (_Iff, a, b) => ({
      intro: {
        fields: [
          ["mp", arrow(a, b)],
          ["mpr", arrow(b, a)],
        ],
      },
    }),
  });

  env.theorem("trivial", True, True.intro);

  env.theorem(
    "False.elim",
    [
      ["C", Prop],
      ["h", False],
    ],
    (C) => C,
    (C, h) => False.rec(0)(lam("_", False, () => C), h),
  );

  env.theorem(
    "absurd",
    [
      ["a", Prop],
      ["b", Prop],
      ["h₁", (a) => a],
      ["h₂", (a) => not(a)],
    ],
    (_a, b) => b,
    (_a, b, h1, h2) => False.elim(b, app(h2, h1)),
  );

  env.theorem(
    "And.left",
    [
      ["a", Prop],
      ["b", Prop],
      ["h", (a, b) => And(a, b)],
    ],
    (a) => a,
    (a, b, h) =>
      And.rec(0)(
        a,
        b,
        lam("_", And(a, b), () => a),
        fun(
          [
            ["ha", a],
            ["_", b],
          ],
          (ha) => ha,
        ),
        h,
      ),
  );

  env.theorem(
    "And.right",
    [
      ["a", Prop],
      ["b", Prop],
      ["h", (a, b) => And(a, b)],
    ],
    (_a, b) => b,
    (a, b, h) =>
      And.rec(0)(
        a,
        b,
        lam("_", And(a, b), () => b),
        fun(
          [
            ["_", a],
            ["hb", b],
          ],
          (_ha, hb) => hb,
        ),
        h,
      ),
  );

  env.theorem(
    "Or.elim",
    [
      ["a", Prop],
      ["b", Prop],
      ["c", Prop],
      ["h", (a, b) => Or(a, b)],
      ["left", (a, _b, c) => arrow(a, c)],
      ["right", (_a, b, c) => arrow(b, c)],
    ],
    (_a, _b, c) => c,
    (a, b, c, h, left, right) => Or.rec(a, b, lam("_", Or(a, b), () => c), left, right, h),
  );

  env.theorem(
    "Iff.mp",
    [
      ["a", Prop],
      ["b", Prop],
      ["h", (a, b) => Iff(a, b)],
    ],
    (a, b) => arrow(a, b),
    (a, b, h) =>
      Iff.rec(0)(
        a,
        b,
        lam("_", Iff(a, b), () => arrow(a, b)),
        fun(
          [
            ["mp", arrow(a, b)],
            ["_", arrow(b, a)],
          ],
          (mp) => mp,
        ),
        h,
      ),
  );

  env.theorem(
    "Iff.mpr",
    [
      ["a", Prop],
      ["b", Prop],
      ["h", (a, b) => Iff(a, b)],
    ],
    (a, b) => arrow(b, a),
    (a, b, h) =>
      Iff.rec(0)(
        a,
        b,
        lam("_", Iff(a, b), () => arrow(b, a)),
        fun(
          [
            ["_", arrow(a, b)],
            ["mpr", arrow(b, a)],
          ],
          (_mp, mpr) => mpr,
        ),
        h,
      ),
  );

  // Quantifiers and equality
  env.inductive({
    name: "Exists",
    params: [
      ["α", Type],
      ["p", (α) => arrow(α, Prop)],
    ],
    universe: Prop,
    largeElim: false,
    ctors: (_Exists, α, p) => ({
      intro: ctor([
        ["w", α],
        ["h", (w) => app(p, w)],
      ]),
    }),
  });

  env.theorem(
    "Exists.elim",
    [
      ["α", Type],
      ["p", (α) => arrow(α, Prop)],
      ["b", Prop],
      ["h₁", (α, p) => exists("x", α, (x) => app(p, x))],
      [
        "h₂",
        (α, p, b) =>
          forall(
            [
              ["a", α],
              ["_", (a) => app(p, a)],
            ],
            () => b,
          ),
      ],
    ],
    (_α, _p, b) => b,
    (α, p, b, h1, h2) => Exists.rec(α, p, lam("_", Exists(α, p), () => b), h2, h1),
  );

  env.inductive({
    name: "Eq",
    params: [
      ["α", Type],
      ["a", (α) => α],
    ],
    indices: [["_", (α) => α]],
    universe: Prop,
    largeElim: true,
    ctors: (EqSelf, α, a) => ({
      refl: { result: EqSelf(α, a, a) },
    }),
  });

  env.theorem(
    "rfl",
    [
      ["α", Type],
      ["a", (α) => α],
    ],
    (α, a) => Eq(α, a, a),
    (α, a) => Eq.refl(α, a),
  );

  env.theorem(
    "Eq.subst",
    [
      ["α", Type],
      ["motive", (α) => arrow(α, Prop)],
      ["a", (α) => α],
      ["b", (α) => α],
      ["h₁", (α, _motive, a, b) => Eq(α, a, b)],
      ["h₂", (_α, motive, a) => app(motive, a)],
    ],
    (_α, motive, _a, b) => app(motive, b),
    (α, motive, a, b, h1, h2) =>
      Eq.rec(0)(
        α,
        a,
        fun(
          [
            ["x", α],
            ["_", (x) => Eq(α, a, x)],
          ],
          (x) => app(motive, x),
        ),
        h2,
        b,
        h1,
      ),
  );

  env.theorem(
    "Eq.symm",
    [
      ["α", Type],
      ["a", (α) => α],
      ["b", (α) => α],
      ["h", (α, a, b) => Eq(α, a, b)],
    ],
    (α, a, b) => Eq(α, b, a),
    (α, a, b, h) => Eq.subst(α, lam("x", α, (x) => Eq(α, x, a)), a, b, h, Eq.refl(α, a)),
  );

  env.theorem(
    "Eq.trans",
    [
      ["α", Type],
      ["a", (α) => α],
      ["b", (α) => α],
      ["c", (α) => α],
      ["h₁", (α, a, b) => Eq(α, a, b)],
      ["h₂", (α, _a, b, c) => Eq(α, b, c)],
    ],
    (α, a, _b, c) => Eq(α, a, c),
    (α, a, b, c, h1, h2) => Eq.subst(α, lam("x", α, (x) => Eq(α, a, x)), b, c, h2, h1),
  );

  env.theorem(
    "congrArg",
    [
      ["α", Type],
      ["β", Type],
      ["a₁", (α) => α],
      ["a₂", (α) => α],
      ["f", (α, β) => arrow(α, β)],
      ["h", (α, _β, a1, a2) => Eq(α, a1, a2)],
    ],
    (_α, β, a1, a2, f) => Eq(β, app(f, a1), app(f, a2)),
    (α, β, a1, a2, f, h) =>
      Eq.subst(α, lam("x", α, (x) => Eq(β, app(f, a1), app(f, x))), a1, a2, h, Eq.refl(β, app(f, a1))),
  );

  // Data
  env.inductive({
    name: "Nat",
    universe: Type,
    ctors: (NatSelf) => ({
      zero: {},
      succ: { fields: [["n", NatSelf]] },
    }),
  });

  env.def(
    "Nat.add",
    [
      ["n", Nat],
      ["m", Nat],
    ],
    Nat,
    (n, m) =>
      Nat.rec(1)(
        lam("_", Nat, () => Nat),
        n,
        fun(
          [
            ["_", Nat],
            ["ih", Nat],
          ],
          (_k, ih) => Nat.succ(ih),
        ),
        m,
      ),
  );

  env.def(
    "Nat.mul",
    [
      ["n", Nat],
      ["m", Nat],
    ],
    Nat,
    (n, m) =>
      Nat.rec(1)(
        lam("_", Nat, () => Nat),
        nat(0),
        fun(
          [
            ["_", Nat],
            ["ih", Nat],
          ],
          (_k, ih) => Nat.add(ih, n),
        ),
        m,
      ),
  );

  env.def(
    "Nat.pred",
    [["n", Nat]],
    Nat,
    (n) =>
      Nat.rec(1)(
        lam("_", Nat, () => Nat),
        nat(0),
        fun(
          [
            ["k", Nat],
            ["_", Nat],
          ],
          (k) => k,
        ),
        n,
      ),
  );

  env.inductive({
    name: "Bool",
    universe: Type,
    ctors: () => ({
      false: {},
      true: {},
    }),
  });

  env.def(
    "Bool.not",
    [["b", Bool]],
    Bool,
    (b) => Bool.rec(1)(lam("_", Bool, () => Bool), Bool.true, Bool.false, b),
  );

  env.inductive({
    name: "Prod",
    params: [
      ["α", Type],
      ["β", Type],
    ],
    universe: Type,
    ctors: (_Prod, α, β) => ({
      mk: {
        fields: [
          ["fst", α],
          ["snd", β],
        ],
      },
    }),
  });

  env.def(
    "Prod.fst",
    [
      ["α", Type],
      ["β", Type],
      ["p", (α, β) => Prod(α, β)],
    ],
    (α) => α,
    (α, β, p) =>
      Prod.rec(1)(
        α,
        β,
        lam("_", Prod(α, β), () => α),
        fun(
          [
            ["a", α],
            ["_", β],
          ],
          (a) => a,
        ),
        p,
      ),
  );

  env.def(
    "Prod.snd",
    [
      ["α", Type],
      ["β", Type],
      ["p", (α, β) => Prod(α, β)],
    ],
    (_α, β) => β,
    (α, β, p) =>
      Prod.rec(1)(
        α,
        β,
        lam("_", Prod(α, β), () => β),
        fun(
          [
            ["_", α],
            ["b", β],
          ],
          (_a, b) => b,
        ),
        p,
      ),
  );

  env.inductive({
    name: "Sigma",
    params: [
      ["α", Type],
      ["β", (α) => arrow(α, Type)],
    ],
    universe: Type,
    ctors: (_Sigma, α, β) => ({
      mk: ctor([
        ["fst", α],
        ["snd", (fst) => app(β, fst)],
      ]),
    }),
  });

  env.def(
    "Sigma.fst",
    [
      ["α", Type],
      ["β", (α) => arrow(α, Type)],
      ["p", (α, β) => Sigma(α, β)],
    ],
    (α) => α,
    (α, β, p) =>
      Sigma.rec(1)(
        α,
        β,
        lam("_", Sigma(α, β), () => α),
        fun(
          [
            ["a", α],
            ["_", (a) => app(β, a)],
          ],
          (a) => a,
        ),
        p,
      ),
  );

  env.def(
    "Sigma.snd",
    [
      ["α", Type],
      ["β", (α) => arrow(α, Type)],
      ["p", (α, β) => Sigma(α, β)],
    ],
    (α, β, p) => app(β, Sigma.fst(α, β, p)),
    (α, β, p) =>
      Sigma.rec(1)(
        α,
        β,
        lam("q", Sigma(α, β), (q) => app(β, Sigma.fst(α, β, q))),
        fun(
          [
            ["a", α],
            ["b", (a) => app(β, a)],
          ],
          (_a, b) => b,
        ),
        p,
      ),
  );
}

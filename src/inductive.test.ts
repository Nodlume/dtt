import { describe, expect, it } from "vitest";
import {
  And,
  Bool,
  Environment,
  Eq,
  Exists,
  False,
  Nat,
  Or,
  Prop,
  Type,
  TypeCheckError,
  app,
  arrow,
  congrArg,
  constant,
  ctor,
  fun,
  lam,
  nat,
  print,
  typeN,
} from "./index.js";

const prelude = (): Environment => Environment.withPrelude();

function rejection(action: (env: Environment) => unknown): string {
  try {
    action(prelude());
  } catch (error) {
    if (error instanceof TypeCheckError) return error.message;
    throw error;
  }
  throw new Error("expected a TypeCheckError");
}

describe("generated recursors", () => {
  it("matches Lean's Nat.rec, with the motive's universe as a level argument", () => {
    const env = prelude();
    expect(print(env.typeOf(Nat.rec, 1))).toBe(
      "∀ motive : Nat → Type, motive 0 → (∀ n : Nat, motive n → motive (Nat.succ n)) → ∀ t : Nat, motive t",
    );
    expect(print(env.typeOf(Nat.rec(0)))).toContain("motive : Nat → Prop");
    expect(print(env.typeOf(Nat.rec(2)))).toContain("motive : Nat → Type 1");
  });

  it("matches Lean's recursors for the logical connectives", () => {
    const env = prelude();
    expect(print(env.typeOf(False.rec, 0))).toBe("∀ (motive : False → Prop) (t : False), motive t");
    expect(print(env.typeOf(And.rec, 0))).toBe(
      "∀ (a : Prop) (b : Prop) (motive : a ∧ b → Prop), (∀ (left : a) (right : b), motive (And.intro a b left right)) → ∀ t : a ∧ b, motive t",
    );
    expect(print(env.typeOf(Or.rec))).toBe(
      "∀ (a : Prop) (b : Prop) (motive : a ∨ b → Prop), (∀ h : a, motive (Or.inl a b h)) → (∀ h : b, motive (Or.inr a b h)) → ∀ t : a ∨ b, motive t",
    );
  });

  it("matches Lean's Eq.rec, where the index and the proof are both abstracted by the motive", () => {
    expect(print(prelude().typeOf(Eq.rec, 1))).toBe(
      "∀ (α : Type) (a : α) (motive : ∀ a_1 : α, Eq α a a_1 → Type), motive a (Eq.refl α a) → ∀ (a_1 : α) (t : Eq α a a_1), motive a_1 t",
    );
  });

  it("records the shape of each declaration", () => {
    const env = prelude();
    expect(env.get(Eq)).toMatchObject({ kind: "inductive", numParams: 2, numIndices: 1, level: 0, ctors: ["Eq.refl"] });
    expect(env.get(Nat.succ)).toMatchObject({ kind: "ctor", inductive: "Nat", index: 1, numParams: 0, numFields: 1 });
    expect(env.get(Exists.intro)).toMatchObject({ kind: "ctor", numParams: 2, numFields: 2 });
    expect(env.get(Nat.rec)).toMatchObject({ kind: "rec", largeElim: true, numMinors: 2, numIndices: 0 });
  });
});

describe("large elimination", () => {
  it("is allowed for data, and for propositions that carry no information", () => {
    const env = prelude();
    for (const name of ["Nat", "Bool", "False", "True", "And", "Iff", "Eq"]) {
      expect(env.get(`${name}.rec`), name).toMatchObject({ largeElim: true });
    }
  });

  it("is refused for Or and Exists, whose proofs hide a choice or a witness", () => {
    const env = prelude();
    expect(env.get(Or.rec)).toMatchObject({ largeElim: false });
    expect(env.get(Exists.rec)).toMatchObject({ largeElim: false });
    expect(() => env.typeOf(Or.rec, 1)).toThrow(/only eliminates into Prop/);
    expect(() => env.typeOf(Exists.rec, 1)).toThrow(/only eliminates into Prop/);
  });

  it("is refused when a single constructor stores data that is not an index", () => {
    const env = prelude();
    const Squash = env.inductive({
      name: "Squash",
      universe: Prop,
      largeElim: false,
      params: [["α", Type]],
      ctors: (_Self, α) => ({
        mk: ctor([["x", α]]),
      }),
    });
    expect(env.get(Squash.rec)).toMatchObject({ largeElim: false });
    expect(Squash.rec.largeElim).toBe(false);
  });

  it("is allowed when the stored data is determined by an index", () => {
    const env = prelude();
    const Is = env.inductive({
      name: "Is",
      universe: Prop,
      largeElim: true,
      params: [["α", Type]],
      indices: [["_", (α) => α]],
      ctors: (Self, α) => ({
        mk: ctor([["x", α]], (x) => Self(α, x)),
      }),
    });
    expect(env.get(Is.rec)).toMatchObject({ largeElim: true });
    expect(Is.rec.largeElim).toBe(true);
  });

  it("requires the level argument exactly when it is allowed", () => {
    expect(() => prelude().typeOf("Nat.rec")).toThrow(/needs the universe of its motive/);
    expect(() => prelude().typeOf("Nat.rec", 0, 1)).toThrow(/needs the universe of its motive/);
    expect(() => prelude().typeOf(Nat.rec)).toThrow(/needs the universe of its motive/);
  });
});

describe("user-defined inductive types", () => {
  function setupList(env: Environment) {
    const List = env.inductive({
      name: "List",
      params: [["α", Type]],
      ctors: (Self, α) => ({
        nil: {},
        cons: ctor([
          ["head", α],
          ["tail", Self(α)],
        ]),
      }),
    });

    const length = env.def(
      "List.length",
      [
        ["α", Type],
        ["xs", (α) => List(α)],
      ],
      Nat,
      (α, xs) =>
        List.rec(1)(
          α,
          lam("_", List(α), () => Nat),
          nat(0),
          fun(
            [
              ["_", α],
              ["_", List(α)],
              ["ih", Nat],
            ],
            (_x, _xs, ih) => Nat.succ(ih),
          ),
          xs,
        ),
    );

    const append = env.def(
      "List.append",
      [
        ["α", Type],
        ["xs", (α) => List(α)],
        ["ys", (α) => List(α)],
      ],
      (α) => List(α),
      (α, xs, ys) =>
        List.rec(1)(
          α,
          lam("_", List(α), () => List(α)),
          ys,
          fun(
            [
              ["x", α],
              ["_", List(α)],
              ["ih", List(α)],
            ],
            (x, _xs, ih) => List.cons(α, x, ih),
          ),
          xs,
        ),
    );

    return { List, length, append };
  }

  it("computes with a parameterised recursive type", () => {
    const env = prelude();
    const { List, length, append } = setupList(env);

    expect(print(env.normalize(length(Nat, List.cons(Nat, nat(7), List.cons(Nat, nat(8), List.nil(Nat))))))).toBe("2");
    expect(
      print(
        env.normalize(
          length(
            Bool,
            append(Bool, List.cons(Bool, Bool.true, List.nil(Bool)), List.cons(Bool, Bool.false, List.nil(Bool))),
          ),
        ),
      ),
    ).toBe("2");
    expect(
      print(env.normalize(append(Nat, List.cons(Nat, nat(1), List.nil(Nat)), List.cons(Nat, nat(2), List.nil(Nat))))),
    ).toBe("List.cons Nat 1 (List.cons Nat 2 (List.nil Nat))");
  });

  it("proves a property of that type by induction", () => {
    const env = prelude();
    const { List, append } = setupList(env);

    const append_nil = env.theorem(
      "List.append_nil",
      [
        ["α", Type],
        ["xs", (α) => List(α)],
      ],
      (α, xs) => Eq(List(α), append(α, xs, List.nil(α)), xs),
      (α, xs) =>
        List.rec(0)(
          α,
          lam("l", List(α), (l) => Eq(List(α), append(α, l, List.nil(α)), l)),
          Eq.refl(List(α), List.nil(α)),
          fun(
            [
              ["x", α],
              ["l", List(α)],
              ["ih", (_x, l) => Eq(List(α), append(α, l, List.nil(α)), l)],
            ],
            (x, l, ih) =>
              congrArg(
                List(α),
                List(α),
                append(α, l, List.nil(α)),
                l,
                lam("t", List(α), (t) => List.cons(α, x, t)),
                ih,
              ),
          ),
          xs,
        ),
    );
    expect(env.get(append_nil)).toMatchObject({ kind: "theorem" });
  });

  it("handles an indexed family, tracking the index through the recursor", () => {
    const env = prelude();
    const Vec = env.inductive({
      name: "Vec",
      params: [["α", Type]],
      indices: [["_", Nat]],
      ctors: (Self, α) => ({
        nil: { result: Self(α, nat(0)) },
        cons: ctor(
          [
            ["n", Nat],
            ["head", α],
            ["tail", (n) => Self(α, n)],
          ],
          (n) => Self(α, Nat.succ(n)),
        ),
      }),
    });

    const vecLength = env.def(
      "Vec.length",
      [
        ["α", Type],
        ["n", Nat],
        ["v", (α, n) => Vec(α, n)],
      ],
      Nat,
      (α, n, v) =>
        Vec.rec(1)(
          α,
          fun(
            [
              ["k", Nat],
              ["_", (k) => Vec(α, k)],
            ],
            () => Nat,
          ),
          nat(0),
          fun(
            [
              ["k", Nat],
              ["_", α],
              ["_", (k) => Vec(α, k)],
              ["ih", Nat],
            ],
            (_k, _h, _t, ih) => Nat.succ(ih),
          ),
          n,
          v,
        ),
    );

    expect(print(env.typeOf(Vec.rec, 1))).toBe(
      "∀ (α : Type) (motive : ∀ a : Nat, Vec α a → Type), motive 0 (Vec.nil α) → (∀ (n : Nat) (head : α) (tail : Vec α n), motive n tail → motive (Nat.succ n) (Vec.cons α n head tail)) → ∀ (a : Nat) (t : Vec α a), motive a t",
    );
    expect(
      print(
        env.normalize(
          vecLength(
            Bool,
            nat(2),
            Vec.cons(Bool, nat(1), Bool.true, Vec.cons(Bool, nat(0), Bool.false, Vec.nil(Bool))),
          ),
        ),
      ),
    ).toBe("2");
    expect(() => env.infer(Vec.cons(Bool, nat(5), Bool.true, Vec.nil(Bool)))).toThrow(/type mismatch/);
  });

  it("gives a function-valued recursive field an induction hypothesis for every argument", () => {
    const env = prelude();
    const Tree = env.inductive({
      name: "Tree",
      ctors: (Self) => ({
        leaf: {},
        node: ctor([["children", arrow(Nat, Self)]]),
      }),
    });

    const leftDepth = env.def("Tree.leftDepth", [["t", Tree]], Nat, (t) =>
      Tree.rec(1)(
        lam("_", Tree, () => Nat),
        nat(0),
        fun(
          [
            ["_", arrow(Nat, Tree)],
            ["ih", arrow(Nat, Nat)],
          ],
          (_c, ih) => Nat.succ(app(ih, nat(0))),
        ),
        t,
      ),
    );

    expect(print(env.typeOf(Tree.rec, 0))).toBe(
      "∀ motive : Tree → Prop, motive Tree.leaf → (∀ children : Nat → Tree, (∀ a : Nat, motive (children a)) → motive (Tree.node children)) → ∀ t : Tree, motive t",
    );
    const nested = Tree.node(lam("_", Nat, () => Tree.node(lam("_", Nat, () => Tree.leaf))));
    expect(print(env.normalize(leftDepth(nested)))).toBe("2");
  });

  it("accepts an empty type and a type with no parameters given a default universe", () => {
    const env = prelude();
    const Empty = env.inductive({ name: "Empty" });
    const Color = env.inductive({
      name: "Color",
      ctors: () => ({
        red: {},
        green: {},
        blue: {},
      }),
    });
    expect(env.get(Empty)).toMatchObject({ ctors: [], level: 1 });
    expect(env.get(Color)).toMatchObject({ ctors: ["Color.red", "Color.green", "Color.blue"], level: 1 });
    expect(print(env.typeOf(Empty.rec, 0))).toBe("∀ (motive : Empty → Prop) (t : Empty), motive t");
  });
});

describe("what an inductive declaration must refuse", () => {
  it.each<[string, (env: Environment) => unknown, RegExp]>([
    [
      "a negative occurrence, which would make False provable",
      (env) =>
        env.inductive({
          name: "Bad",
          ctors: (Self) => ({ mk: ctor([["f", arrow(Self, False)]]) }),
        }),
      /non-positive occurrence of Bad/,
    ],
    [
      "a doubly negative occurrence",
      (env) =>
        env.inductive({
          name: "Bad",
          ctors: (Self) => ({ mk: ctor([["f", arrow(arrow(Self, Nat), Nat)]]) }),
        }),
      /non-positive occurrence of Bad/,
    ],
    [
      "an occurrence nested inside another type",
      (env) => {
        const List = env.inductive({
          name: "List",
          params: [["α", Type]],
          ctors: (Self, α) => ({
            nil: {},
            cons: ctor([["h", α], ["t", Self(α)]]),
          }),
        });
        return env.inductive({
          name: "Rose",
          ctors: (Self) => ({ mk: ctor([["kids", List(Self)]]) }),
        });
      },
      /unsupported way/,
    ],
    [
      "a field too large for the type's universe, which would allow Type : Type",
      (env) =>
        env.inductive({
          name: "Bad",
          ctors: () => ({ mk: ctor([["α", Type]]) }),
        }),
      /too large for Sort 1/,
    ],
    [
      "a constructor that returns a different type",
      (env) =>
        env.inductive({
          name: "Bad",
          ctors: () => ({ mk: { result: Nat } }),
        }),
      /must return Bad/,
    ],
    [
      "a constructor that changes a parameter",
      (env) =>
        env.inductive({
          name: "Bad",
          params: [["α", Type]],
          ctors: (Self) => ({ mk: { result: Self(Nat) } }),
        }),
      /must return Bad α/,
    ],
    [
      "a constructor with the wrong number of indices",
      (env) =>
        env.addInductive({
          name: "Bad",
          numParams: 0,
          type: arrow(Nat, Type),
          ctors: [{ name: "Bad.mk", type: constant("Bad") }],
        }),
      /type expected: Bad has type Nat → Type/,
    ],
    [
      "a recursive field at a different parameter",
      (env) =>
        env.inductive({
          name: "Bad",
          params: [["α", Type]],
          ctors: (Self) => ({ mk: ctor([["x", Self(Nat)]]) }),
        }),
      /unsupported way/,
    ],
    [
      "a type that does not end in a universe",
      (env) => env.addInductive({ name: "Bad", numParams: 0, type: Nat, ctors: [] }),
      /type expected|must end in a universe/,
    ],
    [
      "an ill-typed constructor",
      (env) =>
        env.inductive({
          name: "Bad",
          ctors: () => ({ mk: ctor([["x", Nat.zero]]) }),
        }),
      /type expected/,
    ],
    [
      "a duplicate constructor name",
      (env) =>
        env.addInductive({
          name: "Bad",
          numParams: 0,
          type: Type,
          ctors: [
            { name: "Bad.mk", type: constant("Bad") },
            { name: "Bad.mk", type: constant("Bad") },
          ],
        }),
      /"Bad.mk" is already declared/,
    ],
  ])("%s", (_label, action, pattern) => {
    expect(rejection(action)).toMatch(pattern);
  });

  it("leaves nothing behind when a declaration is refused", () => {
    const env = prelude();
    const before = env.names();
    expect(() =>
      env.inductive({
        name: "Bad",
        ctors: (Self) => ({
          ok: {},
          mk: ctor([["f", arrow(Self, False)]]),
        }),
      }),
    ).toThrow(TypeCheckError);
    expect(env.names()).toEqual(before);
    expect(env.has("Bad")).toBe(false);
    expect(env.has("Bad.ok")).toBe(false);
  });

  it("lets a large field into a proposition, since Prop is impredicative", () => {
    const env = prelude();
    const Inhabited = env.inductive({
      name: "Inhabited",
      universe: Prop,
      largeElim: false,
      params: [["α", typeN(1)]],
      ctors: (_Self, α) => ({
        mk: ctor([["x", α]]),
      }),
    });
    expect(env.get(Inhabited)).toMatchObject({ level: 0 });
    expect(env.get(Inhabited.rec)).toMatchObject({ largeElim: false });
  });
});

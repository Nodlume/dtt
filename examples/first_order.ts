/**
 * First-order logic examples restated as dependent types and proved with kernel-checked proof terms.
 * Paired with `first_order.lean`.
 */
import {
  And,
  Environment,
  Exists,
  False,
  Or,
  Prop,
  Type,
  and,
  app,
  exists,
  forall,
  fun,
  lam,
  not,
  or,
  print,
} from "../src/index.js";

export const env = Environment.withPrelude();

export const Person = env.axiom("Person", Type);
export const Human = env.axiom("Human", [["_", Person]], Prop);
export const Mortal = env.axiom("Mortal", [["_", Person]], Prop);
export const socrates = env.axiom("socrates", Person);
export const father = env.axiom("father", [["_", Person]], Person);
export const Parent = env.axiom("Parent", [["_", Person], ["_", Person]], Prop);

// FOL: forall x. Human(x) -> Mortal(x), Human(socrates) |- Mortal(socrates)
export const all_mortal = env.axiom(
  "all_mortal",
  [
    ["x", Person],
    ["_", (x) => Human(x)],
  ],
  (x) => Mortal(x),
);
export const socrates_human = env.axiom("socrates_human", Human(socrates));

export const socrates_mortal = env.theorem(
  "socrates_mortal",
  Mortal(socrates),
  all_mortal(socrates, socrates_human),
);

// FOL: exists x. Mortal(x)
export const someone_mortal = env.theorem(
  "someone_mortal",
  exists("x", Person, (x) => Mortal(x)),
  Exists.intro(Person, lam("x", Person, (x) => Mortal(x)), socrates, socrates_mortal),
);

// FOL: forall x. Parent(father(x), x) |- forall x. exists y. Parent(y, x)
export const father_is_parent = env.axiom("father_is_parent", [["x", Person]], (x) => Parent(father(x), x));

export const everyone_has_parent = env.theorem(
  "everyone_has_parent",
  forall([["x", Person]], (x) => exists("y", Person, (y) => Parent(y, x))),
  lam("x", Person, (x) => Exists.intro(Person, lam("y", Person, (y) => Parent(y, x)), father(x), father_is_parent(x))),
);

// FOL: exists x. Human(x) |- exists x. Mortal(x)
export const mortal_of_human = env.theorem(
  "mortal_of_human",
  [["h", exists("x", Person, (x) => Human(x))]],
  exists("x", Person, (x) => Mortal(x)),
  (h) =>
    Exists.elim(
      Person,
      lam("x", Person, (x) => Human(x)),
      exists("x", Person, (x) => Mortal(x)),
      h,
      fun(
        [
          ["x", Person],
          ["hx", (x) => Human(x)],
        ],
        (x, hx) => Exists.intro(Person, lam("x", Person, (x) => Mortal(x)), x, all_mortal(x, hx)),
      ),
    ),
);

// Intuitionistic direction of De Morgan: ~(p | q) / (~p | ~q) -> ~(p & q) requires no classical axiom.
export const not_and_of_not_or_not = env.theorem(
  "not_and_of_not_or_not",
  [
    ["p", Prop],
    ["q", Prop],
    ["h", (p, q) => or(not(p), not(q))],
  ],
  (p, q) => not(and(p, q)),
  (p, q, h) =>
    lam("hpq", and(p, q), (hpq) =>
      Or.elim(
        not(p),
        not(q),
        False,
        h,
        lam("hnp", not(p), (hnp) => app(hnp, And.left(p, q, hpq))),
        lam("hnq", not(q), (hnq) => app(hnq, And.right(p, q, hpq))),
      ),
    ),
);

export const checks = [
  `${print(socrates_mortal)} : ${print(env.typeOf(socrates_mortal))}`,
  `${print(everyone_has_parent)} : ${print(env.typeOf(everyone_has_parent))}`,
];

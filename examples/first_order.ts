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

/**
 * Shared environment, created with the prelude, into which every axiom and
 * theorem below is declared; `checks` reads types back from it.
 */
export const env = Environment.withPrelude();

/**
 * The domain of discourse, postulated as an opaque `Type`. The closed terms of
 * it in this file are `socrates` and `father` applied to a person.
 */
export const Person = env.axiom("Person", Type);
/**
 * Unary predicate `Person -> Prop`. The binder is named `_` because the result
 * type does not depend on it; applying it, as in `Human(x)`, builds the
 * proposition.
 */
export const Human = env.axiom("Human", [["_", Person]], Prop);
/** Unary predicate `Person -> Prop`, the conclusion side of `all_mortal`. */
export const Mortal = env.axiom("Mortal", [["_", Person]], Prop);
/** A postulated individual; the witness supplied to `someone_mortal`. */
export const socrates = env.axiom("socrates", Person);
/**
 * Unary function symbol `Person -> Person`. `father(x)` is the witness that
 * discharges the existential in `everyone_has_parent`.
 */
export const father = env.axiom("father", [["_", Person]], Person);
/**
 * Binary predicate `Person -> Person -> Prop`; `Parent(y, x)` reads as
 * "y is a parent of x", matching `father_is_parent`.
 */
export const Parent = env.axiom("Parent", [["_", Person], ["_", Person]], Prop);

// FOL: forall x. Human(x) -> Mortal(x), Human(socrates) |- Mortal(socrates)
/**
 * The universal premise, postulated as a dependent function: given a person
 * `x` and a proof of `Human(x)`, it yields a proof of `Mortal(x)`. The second
 * binder and the result are written as callbacks because their types mention
 * `x`.
 */
export const all_mortal = env.axiom(
  "all_mortal",
  [
    ["x", Person],
    ["_", (x) => Human(x)],
  ],
  (x) => Mortal(x),
);
/** The premise `Human(socrates)`, postulated as an axiom. */
export const socrates_human = env.axiom("socrates_human", Human(socrates));

/**
 * Universal instantiation followed by modus ponens, both expressed as one
 * application: `all_mortal` applied to `socrates` and `socrates_human` is the
 * proof term for `Mortal(socrates)`.
 */
export const socrates_mortal = env.theorem(
  "socrates_mortal",
  Mortal(socrates),
  all_mortal(socrates, socrates_human),
);

// FOL: exists x. Mortal(x)
/**
 * Existential introduction with `socrates` as the witness. `Exists.intro` is
 * given the domain, the predicate as an explicit lambda, the witness, and the
 * proof that the witness satisfies the predicate (`socrates_mortal`).
 */
export const someone_mortal = env.theorem(
  "someone_mortal",
  exists("x", Person, (x) => Mortal(x)),
  Exists.intro(Person, lam("x", Person, (x) => Mortal(x)), socrates, socrates_mortal),
);

// FOL: forall x. Parent(father(x), x) |- forall x. exists y. Parent(y, x)
/** Postulates that `father(x)` is a parent of `x` for every person `x`. */
export const father_is_parent = env.axiom("father_is_parent", [["x", Person]], (x) => Parent(father(x), x));

/**
 * The universal is proved by a lambda over `x`; inside it, the function symbol
 * `father` supplies the existential witness `father(x)` and
 * `father_is_parent(x)` supplies the evidence.
 */
export const everyone_has_parent = env.theorem(
  "everyone_has_parent",
  forall([["x", Person]], (x) => exists("y", Person, (y) => Parent(y, x))),
  lam("x", Person, (x) => Exists.intro(Person, lam("y", Person, (y) => Parent(y, x)), father(x), father_is_parent(x))),
);

// FOL: exists x. Human(x) |- exists x. Mortal(x)
/**
 * Takes the existential hypothesis as the binder `h` and eliminates it with
 * `Exists.elim`. The result proposition is passed as a closed term, so the
 * witness stays local to the continuation, which receives an arbitrary `x`
 * with `hx : Human(x)` and repackages it via `all_mortal` and `Exists.intro`.
 */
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

/**
 * `(~p | ~q) -> ~(p & q)`: the De Morgan direction that holds intuitionistically,
 * so the proof uses no classical axiom. The negation is proved as a lambda from
 * `p & q` to `False`: `Or.elim` splits `h`, and each branch applies its
 * negation (via `app`, since `hnp`/`hnq` are terms) to the matching projection
 * of the conjunction.
 */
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

/**
 * `term : type` strings for `socrates_mortal` and `everyone_has_parent`, with
 * each type read back from the environment via `env.typeOf` rather than
 * restated.
 */
export const checks = [
  `${print(socrates_mortal)} : ${print(env.typeOf(socrates_mortal))}`,
  `${print(everyone_has_parent)} : ${print(env.typeOf(everyone_has_parent))}`,
];

import { describe, expect, it } from "vitest";
import { print } from "../src/index.js";
import {
  all_mortal,
  checks,
  env,
  everyone_has_parent,
  father,
  Human,
  mortal_of_human,
  Mortal,
  not_and_of_not_or_not,
  Person,
  socrates,
  socrates_human,
  socrates_mortal,
  someone_mortal,
} from "./first_order.js";

describe("first_order example", () => {
  it("declares the vocabulary as axioms and the derived results as theorems", () => {
    for (const axiom of [Person, Human, Mortal, socrates, father, all_mortal, socrates_human]) {
      expect(env.get(axiom)).toMatchObject({ kind: "axiom" });
    }
    for (const thm of [socrates_mortal, someone_mortal, everyone_has_parent, mortal_of_human, not_and_of_not_or_not]) {
      expect(env.get(thm)).toMatchObject({ kind: "theorem" });
    }
  });

  it("states the theorems with the expected propositions", () => {
    expect(print(env.typeOf(socrates_mortal))).toBe("Mortal socrates");
    expect(print(env.typeOf(someone_mortal))).toBe("∃ x : Person, Mortal x");
    expect(print(env.typeOf(everyone_has_parent))).toBe("∀ x : Person, ∃ y : Person, Parent y x");
  });

  it("type-checks the proof term of socrates_mortal against its statement", () => {
    expect(env.hasType(all_mortal(socrates, socrates_human), Mortal(socrates))).toBe(true);
    // The same proof term does not inhabit a different proposition.
    expect(env.hasType(all_mortal(socrates, socrates_human), Human(socrates))).toBe(false);
  });

  it("reports term : type strings read back from the environment", () => {
    expect(checks).toHaveLength(2);
    expect(checks[0]).toMatch(/ : Mortal socrates$/);
    expect(checks[1]).toMatch(/ : ∀ x : Person, ∃ y : Person, Parent y x$/);
  });

  it("rejects redeclaring an existing name in a cloned environment", () => {
    const copy = env.clone();
    expect(() => copy.axiom("Person", Person)).toThrow(/already declared/);
    expect(copy.has("socrates_mortal")).toBe(true);
  });
});
